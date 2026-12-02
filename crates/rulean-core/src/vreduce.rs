//! The recursor, quotient, `Nat` and `String` rules of engine V (spec perf/19.7).
//!
//! `v_iota` is the step of `v_whnf_core` for a constant at the head of a spine: iota for a recursor and the two quotient rules. `v_nat_step` is the step of `v_whnf` for the `Nat` operations on literals. Each rule follows the rule of engine R. If engine V cannot follow the rule of engine R exactly, the value stays stuck or engine V stops, so engine V never accepts a step that engine R does not make.
//!
//! The major premise of a recursor can also become a constructor application by the K rule, by structure eta, by the change of a `Nat` literal or a `String` literal to its constructor form. These steps follow `to_ctor_when_k`, `to_ctor_when_struct` and `string_lit_to_constructor` of engine R.

use rulean_nat::Nat;
use rulean_store::{Base, Expr, ExprId, LevelListId, Literal, NameId, NatId, Raw};

use crate::env::ConstKind;
use crate::pin::{PIN_NAT, PIN_STRING};
use crate::source::Source;
use crate::tc::{Checker, NAT_POW, NAT_SHL};
use crate::vvalue::{VHead, VId, VNode, VSpine};
use crate::whnf::find_rule;

/// A handle to a `Nat` literal of engine V.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NRef {
    Zero,
    Store(NatId),
    Arena(u32),
}

/// The largest number of limbs of a result of a `Nat` operation that goes into the store. A larger result is a `Big` value of the arena.
const BIG_LIMBS: usize = 2;

/// The bound of the count of `Nat.pow` and `Nat.shiftLeft`, as `get_count_arg` of engine R.
const COUNT_MAX: u64 = u32::MAX as u64;

/// The depth of the locals of a type that a reduction step needs (the K rule and structure eta). It is larger than the depth of each binder of a check, so a local of the step is not a local of the context.
pub(crate) const V_TYPE_DEPTH: u32 = 1 << 24;

impl<S: Source<B>, B: Base> Checker<S, B> {
    /// The iota or quotient step of the constant `c` applied to `sp`, or `VId::NONE`.
    pub(crate) fn v_iota(&mut self, c: NameId, ls: LevelListId, sp: VSpine) -> VId {
        if sp == VSpine::NIL {
            return VId::NONE;
        }
        let s = self.env.find(c);
        if s == 0 {
            return VId::NONE;
        }
        let is_rec = matches!(self.env.at(s).kind, ConstKind::Rec(_));
        if is_rec {
            return self.v_rec_step(s, c, ls, sp);
        }
        let is_quot = matches!(self.env.at(s).kind, ConstKind::Quot { .. });
        if is_quot && self.env.quot_initialized() {
            return self.v_quot_step(c, sp);
        }
        VId::NONE
    }

    /// The iota step of the recursor in the slot `slot`.
    fn v_rec_step(&mut self, slot: u32, c: NameId, ls: LevelListId, sp: VSpine) -> VId {
        let r = match self.rec_shape(slot) {
            Some(r) => r,
            None => return VId::NONE,
        };
        let b = self.vs.stk.len();
        let n = self.vs.a.spine_push_args(sp, &mut self.vs.stk);
        let res = self.v_rec_args(slot, c, ls, r, b, n);
        self.vs.stk.truncate(b);
        res
    }

    /// The body of `v_rec_step`, with the `n` arguments of the spine on `stk` from index `b`.
    fn v_rec_args(
        &mut self,
        slot: u32,
        c: NameId,
        ls: LevelListId,
        r: crate::whnf::RecShape,
        b: usize,
        n: usize,
    ) -> VId {
        let mi = r.major_idx as usize;
        if mi >= n {
            return VId::NONE;
        }
        let m0 = self.vs.stk[b + mi];
        let induct = self.major_induct(slot, r.major_idx);
        // The K rule comes first, as `to_cnstr_when_K` of engine R: a major premise whose type is the type of the nullary constructor becomes the constructor.
        let mut major = VId::NONE;
        if r.k && !(self.vs.d.deriving && self.vs.a.is_open(m0)) {
            major = self.v_k_major(induct, r.nparams, m0);
        }
        if major == VId::NONE {
            // With `no_whnf_prop_major`, engine R does not reduce a major premise that is a proof. A value of engine V is already evaluated, so engine V cannot follow this rule.
            if self.flags.no_whnf_prop_major && !self.major_not_prop(slot, r.major_idx) {
                return self.v_stop();
            }
            major = self.v_whnf(m0);
        }
        if self.vs.bad {
            return VId::NONE;
        }
        let lit = match self.vs.a.node(major) {
            VNode::Lit(Literal::Nat(_)) | VNode::Big(_) => self.v_nat_of(major),
            _ => None,
        };
        if let Some(x) = lit {
            if !self.pin_on(PIN_NAT) {
                return VId::NONE;
            }
            major = self.v_nat_ctor(x);
        }
        if lit.is_none() {
            major = self.v_str_whnf(major);
        }
        if lit.is_none() && !self.vs.bad {
            major = self.v_struct_major(slot, induct, major);
            if self.vs.bad {
                return VId::NONE;
            }
        }
        let (k, msp) = match self.vs.a.node(major) {
            VNode::Neu(VHead::Const(k, _), msp) => (k, msp),
            _ => return VId::NONE,
        };
        let rule = match &self.env.at(slot).kind {
            ConstKind::Rec(info) => match find_rule(&info.rules, k) {
                Some(x) => x,
                None => return VId::NONE,
            },
            _ => return VId::NONE,
        };
        let nf = rule.nfields as usize;
        let mn = self.vs.a.spine_len(msp) as usize;
        let np = self.env.at(slot).lparams.len();
        if nf > mn || self.st.level_list_items(ls).len() != np {
            return VId::NONE;
        }
        let sub = self.v_sub_of(c, ls, np);
        let mut f = self.v_eval(rule.rhs, crate::vvalue::VEnv::NIL, sub);
        let mut i = 0;
        while i < r.nprefix as usize && !self.vs.bad {
            let x = self.vs.stk[b + i];
            f = self.v_apply(f, x);
            i += 1;
        }
        let mb = self.vs.stk.len();
        self.vs.a.spine_push_args(msp, &mut self.vs.stk);
        let mut j = mn - nf;
        while j < mn && !self.vs.bad {
            let x = self.vs.stk[mb + j];
            f = self.v_apply(f, x);
            j += 1;
        }
        self.vs.stk.truncate(mb);
        let mut k2 = mi + 1;
        while k2 < n && !self.vs.bad {
            let x = self.vs.stk[b + k2];
            f = self.v_apply(f, x);
            k2 += 1;
        }
        if self.vs.bad { VId::NONE } else { f }
    }

    /// The weak head normal form of the constructor form of `v` if `v` is a string literal and the `String` extension is on (`string_lit_to_constructor`). Else `v`.
    pub(crate) fn v_str_whnf(&mut self, v: VId) -> VId {
        let s = match self.vs.a.node(v) {
            VNode::Lit(Literal::Str(s)) => s,
            _ => return v,
        };
        if !self.pin_on(PIN_STRING) {
            return v;
        }
        let e = self.string_lit_to_constructor(s);
        let c = self.v_eval(e, crate::vvalue::VEnv::NIL, crate::vvalue::VSub::ID);
        self.v_whnf(c)
    }

    /// The K rule (`to_cnstr_when_K`): the nullary constructor of `induct` with the parameters of the type of `m`, if the type of the constructor is equal to the type of `m`. Else `VId::NONE`.
    fn v_k_major(&mut self, induct: NameId, nparams: u32, m: VId) -> VId {
        let t = self.v_type(m, V_TYPE_DEPTH);
        if self.vs.bad {
            return VId::NONE;
        }
        let w = self.v_whnf(t);
        if self.vs.bad {
            return VId::NONE;
        }
        let (n, ls, sp) = match self.vs.a.node(w) {
            VNode::Neu(VHead::Const(n, ls), sp) => (n, ls, sp),
            _ => return VId::NONE,
        };
        if n != induct {
            return VId::NONE;
        }
        let c = match self.v_first_ctor(induct) {
            Some(c) => c,
            None => return VId::NONE,
        };
        let nc = self.v_ctor_prefix(c, ls, sp, nparams);
        let nt = self.v_type(nc, V_TYPE_DEPTH);
        if self.vs.bad || !self.v_eq(w, nt, V_TYPE_DEPTH) {
            return VId::NONE;
        }
        nc
    }

    /// Structure eta on a major premise (`to_cnstr_when_structure`): `S.mk ps m.1 ... m.n` for a major premise `m` of a structure type `S ps` that is not a constructor application. Else `m`.
    fn v_struct_major(&mut self, slot: u32, induct: NameId, m: VId) -> VId {
        match self.vs.a.node(m) {
            VNode::Neu(VHead::Const(k, _), _) => {
                if self.ctor_shape(k).is_some() {
                    return m;
                }
            }
            VNode::Neu(..) => {}
            _ => return m,
        }
        if !self.v_struct_like(induct) || (self.vs.d.deriving && self.vs.a.is_open(m)) {
            return m;
        }
        let t = self.v_type(m, V_TYPE_DEPTH);
        if self.vs.bad {
            return m;
        }
        let w = self.v_whnf(t);
        if self.vs.bad {
            return m;
        }
        let (n, ls, sp) = match self.vs.a.node(w) {
            VNode::Neu(VHead::Const(n, ls), sp) => (n, ls, sp),
            _ => return m,
        };
        if n != induct {
            return m;
        }
        let no_eta = if self.flags.eta_subsingleton_major {
            self.rec_into_prop_only(slot)
        } else {
            self.v_is_prop(w, V_TYPE_DEPTH)
        };
        if no_eta || self.vs.bad {
            return m;
        }
        self.v_eta_expand(induct, ls, sp, m)
    }

    /// `S.mk ps m.1 ... m.n` for the structure `S` with the levels `ls` and the parameters at the start of the spine `sp` of the type of `m`.
    pub(crate) fn v_eta_expand(
        &mut self,
        induct: NameId,
        ls: LevelListId,
        sp: VSpine,
        m: VId,
    ) -> VId {
        let c = match self.v_first_ctor(induct) {
            Some(c) => c,
            None => return m,
        };
        let (np, nf) = match self.ctor_shape(c) {
            Some((_, p, f)) => (p, f),
            None => return m,
        };
        let mut r = self.v_ctor_prefix(c, ls, sp, np);
        let mut i = 0;
        while i < nf && !self.vs.bad {
            let p = self.v_proj(induct, i, m);
            r = self.v_apply(r, p);
            i += 1;
        }
        r
    }

    /// The constructor `c` with the levels `ls` applied to the first `np` arguments of the spine `sp`, or to all of them if the spine is shorter.
    fn v_ctor_prefix(&mut self, c: NameId, ls: LevelListId, sp: VSpine, np: u32) -> VId {
        let b = self.vs.stk.len();
        let n = self.vs.a.spine_push_args(sp, &mut self.vs.stk);
        let k = if n < np as usize { n } else { np as usize };
        let r = self
            .vs
            .a
            .mk_neu(VHead::Const(c, ls), VSpine::NIL, &self.vs.stk[b..b + k]);
        self.vs.stk.truncate(b);
        r
    }

    /// The first constructor of the inductive type `n`.
    pub(crate) fn v_first_ctor(&mut self, n: NameId) -> Option<NameId> {
        let s = self.env.find(n);
        if s == 0 {
            return None;
        }
        match &self.env.at(s).kind {
            ConstKind::Induct(i) => i.ctors.first().copied(),
            _ => None,
        }
    }

    /// True if `n` is an inductive type with one constructor, no indices and no recursion.
    pub(crate) fn v_struct_like(&mut self, n: NameId) -> bool {
        let s = self.env.find(n);
        if s == 0 {
            return false;
        }
        match &self.env.at(s).kind {
            ConstKind::Induct(i) => i.ctors.len() == 1 && i.nindices == 0 && !i.is_rec,
            _ => false,
        }
    }

    /// The literal `x` as a constructor application: `Nat.zero`, or `Nat.succ` of the literal `x - 1`.
    pub(crate) fn v_nat_ctor(&mut self, x: NRef) -> VId {
        let e = self.st.level_list_empty();
        let zero = Nat::zero();
        if self.v_nat_ref(x, &zero).is_zero() {
            return self
                .vs
                .a
                .mk(VNode::Neu(VHead::Const(self.b.nat_zero, e), VSpine::NIL));
        }
        let p = self.v_nat_ref(x, &zero).sub(&Nat::from_u64(1));
        let a = self.v_nat_lit(p);
        let h = self
            .vs
            .a
            .mk(VNode::Neu(VHead::Const(self.b.nat_succ, e), VSpine::NIL));
        self.v_apply(h, a)
    }

    /// True if `a` and `b` are both `Nat` literals (of the store or of the arena), and `Some` of the result of the compare of their numbers. `None` if one of them is not a literal.
    pub(crate) fn v_nat_lit_eq(&mut self, a: VId, b: VId) -> Option<bool> {
        let lit_a = matches!(
            self.vs.a.node(a),
            VNode::Lit(Literal::Nat(_)) | VNode::Big(_)
        );
        let lit_b = matches!(
            self.vs.a.node(b),
            VNode::Lit(Literal::Nat(_)) | VNode::Big(_)
        );
        if !lit_a || !lit_b {
            return None;
        }
        match (self.v_nat_of(a), self.v_nat_of(b)) {
            (Some(x), Some(y)) => {
                let zero = Nat::zero();
                Some(self.v_nat_ref(x, &zero) == self.v_nat_ref(y, &zero))
            }
            _ => None,
        }
    }

    /// The value of the literal `v`.
    pub(crate) fn v_nat_lit(&mut self, v: Nat) -> VId {
        if v.limb_count() > BIG_LIMBS {
            return self.vs.a.big(v);
        }
        let id = self.st.intern_nat(v);
        self.vs.a.mk(VNode::Lit(Literal::Nat(id)))
    }

    /// The quotient step: `Quot.lift f h (Quot.mk r a)` is `f a`, and `Quot.ind h (Quot.mk r a)` is `h a`.
    fn v_quot_step(&mut self, c: NameId, sp: VSpine) -> VId {
        let mk_pos: usize = if c == self.b.quot_lift {
            5
        } else if c == self.b.quot_ind {
            4
        } else {
            return VId::NONE;
        };
        let b = self.vs.stk.len();
        let n = self.vs.a.spine_push_args(sp, &mut self.vs.stk);
        let res = self.v_quot_args(mk_pos, b, n);
        self.vs.stk.truncate(b);
        res
    }

    fn v_quot_args(&mut self, mk_pos: usize, b: usize, n: usize) -> VId {
        if n <= mk_pos {
            return VId::NONE;
        }
        let m0 = self.vs.stk[b + mk_pos];
        let mk = self.v_whnf(m0);
        if self.vs.bad {
            return VId::NONE;
        }
        let a = match self.vs.a.node(mk) {
            VNode::Neu(VHead::Const(m, _), msp) => {
                if m != self.b.quot_mk || self.vs.a.spine_len(msp) != 3 {
                    return VId::NONE;
                }
                self.vs.a.spine_last(msp)
            }
            _ => return VId::NONE,
        };
        let f = self.vs.stk[b + 3];
        let mut r = self.v_apply(f, a);
        let mut i = mk_pos + 1;
        while i < n && !self.vs.bad {
            let x = self.vs.stk[b + i];
            r = self.v_apply(r, x);
            i += 1;
        }
        if self.vs.bad { VId::NONE } else { r }
    }

    /// The literal of a value in weak head normal form, as a handle: zero (`Nat.zero` or a zero literal), a literal of the store or a `Big` value of the arena. `None` for a value that is not a literal. The operations read the numbers by handle, so a large number is not copied.
    pub(crate) fn v_nat_of(&mut self, w: VId) -> Option<NRef> {
        // A stop gives `VId::NONE`.
        if self.vs.bad {
            return None;
        }
        match self.vs.a.node(w) {
            VNode::Lit(Literal::Nat(n)) => {
                if self.st.nat(n).is_zero() {
                    Some(NRef::Zero)
                } else {
                    Some(NRef::Store(n))
                }
            }
            VNode::Big(i) => Some(NRef::Arena(i)),
            VNode::Neu(VHead::Const(z, _), sp) if z == self.b.nat_zero && sp == VSpine::NIL => {
                Some(NRef::Zero)
            }
            _ => None,
        }
    }

    /// The number of the handle `r`.
    pub(crate) fn v_nat_ref<'a>(&'a self, r: NRef, zero: &'a Nat) -> &'a Nat {
        match r {
            NRef::Zero => zero,
            NRef::Store(n) => self.st.nat(n),
            NRef::Arena(i) => self.vs.a.big_nat(i),
        }
    }

    /// The `Nat` step of `v_whnf` (`reduce_nat`): `Nat.succ` and the binary operations on literals. `VId::NONE` if the rule does not apply.
    pub(crate) fn v_nat_step(&mut self, v: VId) -> VId {
        let (c, ls, sp) = match self.vs.a.node(v) {
            VNode::Neu(VHead::Const(c, ls), sp) => (c, ls, sp),
            _ => return VId::NONE,
        };
        if !self.pin_on(PIN_NAT) || ls != self.st.level_list_empty() {
            return VId::NONE;
        }
        let len = self.vs.a.spine_len(sp);
        if len == 1 && c == self.b.nat_succ {
            let a = self.vs.a.spine_last(sp);
            let w = self.v_whnf(a);
            return match self.v_nat_of(w) {
                Some(x) => {
                    let zero = Nat::zero();
                    let r = self.v_nat_ref(x, &zero).succ();
                    self.v_nat_sized(r)
                }
                None => VId::NONE,
            };
        }
        if len != 2 {
            return VId::NONE;
        }
        let op = self.nat_op_name_index(c);
        if op >= self.b.nat_op_names.len() || !self.pin_on(1 << op) {
            return VId::NONE;
        }
        if let Some(w) = self.v_ground_origin(v) {
            return w;
        }
        let a1 = self.vs.a.spine_arg(sp, 0);
        let a2 = self.vs.a.spine_arg(sp, 1);
        let w1 = self.v_whnf(a1);
        let x1 = match self.v_nat_of(w1) {
            Some(x) => x,
            None => return VId::NONE,
        };
        let w2 = self.v_whnf(a2);
        let x2 = match self.v_nat_of(w2) {
            Some(x) => x,
            None => return VId::NONE,
        };
        if self.vs.bad {
            return VId::NONE;
        }
        self.v_nat_bin(op, x1, x2)
    }

    /// A literal result whose size engine R checks. A literal above the bound is a fault of engine R, so engine V stops.
    fn v_nat_sized(&mut self, r: Nat) -> VId {
        if Self::nat_size(&r) > self.nat_max {
            return self.v_stop();
        }
        self.v_nat_lit(r)
    }

    /// The binary operation `op` on two literals, as `nat_bin` of engine R. The operands are read in the store and are not copied.
    fn v_nat_bin(&mut self, op: usize, n1: NRef, n2: NRef) -> VId {
        let zero = Nat::zero();
        if op == NAT_POW || op == NAT_SHL {
            let v1 = self.v_nat_ref(n1, &zero);
            if op == NAT_SHL && v1.is_zero() {
                return self.v_nat_lit(Nat::zero());
            }
            let k = match self.v_nat_ref(n2, &zero).to_u64() {
                Some(k) if k <= COUNT_MAX => k,
                _ => return self.v_stop(),
            };
            let size = Self::nat_size(v1);
            if op == NAT_POW {
                let one = Nat::from_u64(1);
                if v1.compare(&one) == core::cmp::Ordering::Greater
                    && k != 0
                    && size > self.nat_max / k
                {
                    return self.v_stop();
                }
                let r = self.v_nat_ref(n1, &zero).pow(k);
                return self.v_nat_lit(r);
            }
            if size + k / 8 + 1 > self.nat_max {
                return self.v_stop();
            }
            let r = self.v_nat_ref(n1, &zero).shift_left(k);
            return self.v_nat_lit(r);
        }
        let v1 = self.v_nat_ref(n1, &zero);
        let v2 = self.v_nat_ref(n2, &zero);
        match op {
            crate::tc::NAT_ADD => {
                let r = v1.add(v2);
                self.v_nat_sized(r)
            }
            crate::tc::NAT_SUB => {
                let r = v1.sub(v2);
                self.v_nat_sized(r)
            }
            crate::tc::NAT_MUL => {
                let r = v1.mul(v2);
                self.v_nat_sized(r)
            }
            crate::tc::NAT_BEQ => {
                let r = v1.beq(v2);
                self.v_bool(r)
            }
            crate::tc::NAT_BLE => {
                let r = v1.ble(v2);
                self.v_bool(r)
            }
            _ => {
                let r = match op {
                    crate::tc::NAT_GCD => v1.gcd(v2),
                    crate::tc::NAT_MOD => v1.rem(v2),
                    crate::tc::NAT_DIV => v1.div(v2),
                    crate::tc::NAT_LAND => v1.land(v2),
                    crate::tc::NAT_LOR => v1.lor(v2),
                    crate::tc::NAT_XOR => v1.xor(v2),
                    crate::tc::NAT_SHR => v1.shift_right_nat(v2),
                    _ => return VId::NONE,
                };
                self.v_nat_lit(r)
            }
        }
    }

    /// The value of `v` from engine G, if `v` has a source term (`v_note_origin`) and engine G computes a `Bool` or a `Nat` value of the term. Engine G does not make values in the arena, so a large computation does not stop engine V on the arena bound (spec perf/19.33).
    fn v_ground_origin(&mut self, v: VId) -> Option<VId> {
        let e = match self.vs.origin.get(Raw::from(v.0), 0) {
            Some(e) => ExprId(e),
            None => return None,
        };
        let w = match self.ground_scalar(e) {
            Some(w) => w,
            None => return None,
        };
        if w == self.b.e_bool_true || w == self.b.e_bool_false {
            return Some(self.v_bool(w == self.b.e_bool_true));
        }
        if w == self.b.e_nat_zero {
            return Some(self.v_nat_lit(Nat::zero()));
        }
        match self.st.node(w) {
            Expr::Lit(Literal::Nat(id)) => {
                let x = self.st.nat(id).clone();
                Some(self.v_nat_lit(x))
            }
            _ => None,
        }
    }

    fn v_bool(&mut self, x: bool) -> VId {
        let c = if x {
            self.b.bool_true
        } else {
            self.b.bool_false
        };
        let e = self.st.level_list_empty();
        self.vs.a.mk(VNode::Neu(VHead::Const(c, e), VSpine::NIL))
    }
}
