//! Definitional equality of engine V (spec perf/19.8).
//!
//! `v_eq(a, b, d)` gives true if engine V finds that the values `a` and `b` are definitionally equal at depth `d`. A false result only means that engine V did not find the equality, because engine V only accepts. Engine R then checks the declaration again.
//!
//! The steps are: the same handle; the equality cache; `whnf_core` of both sides and the compare of the structure, where two binder bodies first compare with no eval (`v_same_body`); proof irrelevance; lazy delta, with the side of the larger definitional height first; eta for a lambda and a neutral value; structure eta; the unit-like rule; the `Nat` constructor rules and the `String` literal rule. The cache key is the pair of handles. The locals are canonical, so a cache entry under a local is valid in each context.

use rulean_format::Hints;
use rulean_nat::Nat;
use rulean_store::{Base, Expr, ExprId, Literal};

use crate::pin::PIN_NAT;
use crate::source::Source;
use crate::tc::Checker;
use crate::veval::{V_MAX_DEPTH, V_RED_DEPTH, eq_slot};
use crate::vvalue::{Slot, VClo, VHead, VId, VNode, VSpine};
use crate::{expr, level};

/// The largest number of lazy delta steps of one `v_eq` call.
const DELTA_STEPS: u32 = 10_000;

/// The work count that one compare of the arguments before an unfold can use (`v_try_struct`).
const TRY_WORK: u64 = 1 << 14;

/// The work count and the arena growth that one compare again after a stopped try can use (`v_retry_struct`).
const RETRY_WORK: u64 = 1 << 23;
const RETRY_BYTES: usize = 256 << 20;

/// The largest number of steps that lazy delta unfolds the side of a taken branch (row O8 of spec 05.7.3), as `TAKEN_STEPS` of engine F.
const TAKEN_STEPS: u32 = 32;

/// The steps of the offset view of one value (row O11 of spec 05.7.3), as `OFFSET_STEPS` of engine F.
const OFFSET_STEPS: u32 = 16;

/// The depth of the offset view in the second argument of `Nat.add`, as `OFFSET_DEPTH` of engine F.
const OFFSET_DEPTH: u32 = 2;

impl<S: Source<B>, B: Base> Checker<S, B> {
    /// True if engine V finds that `a` and `b` are definitionally equal at depth `d`.
    pub fn v_eq(&mut self, a: VId, b: VId, d: u32) -> bool {
        if self.vs.bad {
            return false;
        }
        if a == b {
            return true;
        }
        let a = self.v_force(a);
        let b = self.v_force(b);
        if self.vs.bad {
            return false;
        }
        if a == b {
            return true;
        }
        let (x, y) = if a.0 < b.0 { (a, b) } else { (b, a) };
        let slot = eq_slot(x, y, self.vs.eq_bits);
        if self.vs.eqs[slot].r != 0 && self.vs.eqs[slot].a == x.0 && self.vs.eqs[slot].b == y.0 {
            self.vs.stats.eq_hits += 1;
            return self.vs.eqs[slot].r == 1;
        }
        if self.vs.depth >= V_MAX_DEPTH || self.vs.rdepth >= V_RED_DEPTH {
            self.v_stop();
            return false;
        }
        if self.v_spent() {
            return false;
        }
        self.vs.stats.eqs += 1;
        self.vs.depth += 1;
        self.vs.rdepth += 1;
        let r = self.v_eq_core(a, b, d);
        self.vs.depth -= 1;
        self.vs.rdepth -= 1;
        if !self.vs.bad {
            self.vs.eq_fills += 1;
            self.vs.eqs[slot].a = x.0;
            self.vs.eqs[slot].b = y.0;
            self.vs.eqs[slot].r = if r { 1 } else { 2 };
        }
        r && !self.vs.bad
    }

    fn v_eq_core(&mut self, a: VId, b: VId, d: u32) -> bool {
        let cand = self.v_is_scalar(a) || self.v_is_scalar(b);
        let w0 = self.vs.stats.work();
        let mut x = self.v_whnf_core(a);
        let mut y = self.v_whnf_core(b);
        if cand {
            self.vs.stats.gw[7] += 1;
            self.vs.stats.gw[8] += self.vs.stats.work() - w0;
            if x != a || y != b {
                self.vs.stats.gw[9] += 1;
            }
        }
        if self.vs.bad {
            return false;
        }
        // A closed computation against a `Bool` or `Nat` value goes to engine G first, as in `ground_defeq` of engine R (spec perf/19.33).
        if x != y
            && let Some(r) = self.v_eq_ground(x, y)
        {
            return r;
        }
        // Two applications of the same head compare their arguments before lazy delta, as in the official algorithm.
        let t0 = self.vs.stats.try_stops;
        if x == y || self.v_try_struct(x, y, d) {
            return true;
        }
        // The pair whose last compare stopped on the bound of `v_try_struct`, if any.
        let mut gx = VId::NONE;
        let mut gy = VId::NONE;
        if self.vs.stats.try_stops != t0 {
            gx = x;
            gy = y;
        }
        // Proof irrelevance, before lazy delta as in engine R, so that two proofs of the same proposition do not unfold. A value that is not a proof by the form of its declared type skips the two type computations.
        let pi = if self.v_not_proof(x) {
            0
        } else {
            self.v_proof_irrel(x, y, d)
        };
        if pi != 0 || self.vs.bad {
            return pi == 1 && !self.vs.bad;
        }
        // A string literal and an application of `String.ofList` compare by the constructor form of the literal, before lazy delta unfolds `String.ofList` (`try_string_lit_expansion`).
        if self.v_eq_str(x, y, d) || self.v_eq_str(y, x, d) {
            return !self.vs.bad;
        }
        // Lazy delta: unfold the side with the larger height, or both sides if the heights are the same.
        let mut steps = 0;
        let mut done = false;
        let mut found = false;
        // The side of a taken branch: -1 unfolds `x`, 1 unfolds `y`, 0 is the order of the heights.
        let mut lead = 0;
        let mut taken = 0;
        while !done && !self.vs.bad {
            let hx = self.v_height(x);
            let hy = self.v_height(y);
            // The offset rule comes before each step, as `is_def_eq_offset` of engine R and `conv_offset` of engine F (row O11 of spec 05.7.3).
            if self.v_eq_offset(x, y, d) {
                found = true;
                done = true;
            } else if self.vs.bad || (hx == 0 && hy == 0) {
                done = true;
            } else if steps >= DELTA_STEPS {
                self.v_stop();
                done = true;
            } else {
                steps += 1;
                // The side with the larger height unfolds first. If the heads are different, a `Nat` operation that waits unfolds after the other side (row O10 of spec 05.7.3).
                let mut c = if hx > hy {
                    -1
                } else if hy > hx {
                    1
                } else {
                    0
                };
                // If the side with the smaller height has the other side as an argument, as in `ite c a b =?= a`, that side unfolds first, for at most `TAKEN_STEPS` steps (row O8 of spec 05.7.3). A branch that the condition takes then gives the other side with no unfold of it.
                let same = self.v_same_head(x, y);
                if same || taken >= TAKEN_STEPS {
                    lead = 0;
                } else if lead == 0 && c > 0 && self.v_spine_holds(x, y) {
                    lead = -1;
                } else if lead == 0 && c < 0 && self.v_spine_holds(y, x) {
                    lead = 1;
                }
                if lead != 0 {
                    c = lead;
                    taken += 1;
                }
                if !same {
                    let wx = self.v_nat_waits(x);
                    let wy = self.v_nat_waits(y);
                    if wx && !wy {
                        c = 1;
                    } else if wy && !wx {
                        c = -1;
                    }
                }
                // A side with no definition at the head does not unfold. If that side is a projection of a folded structure, the projection is reduced first, and the other side unfolds only if the projection does not reduce, as in engine F. On `perf/unfold-before-literal`, `HAdd.hAdd` unfolds to a projection of the instance `instHAdd`. Without this step, `List.sum` on the other side unfolds to its weak head normal form before the projection gives `Nat.add`.
                let mut px = VId::NONE;
                let mut py = VId::NONE;
                if hx == 0 {
                    c = 1;
                    px = self.v_proj_whnf(x);
                } else if hy == 0 {
                    c = -1;
                    py = self.v_proj_whnf(y);
                }
                if px != VId::NONE {
                    x = self.v_whnf_core(px);
                } else if py != VId::NONE {
                    y = self.v_whnf_core(py);
                } else {
                    // The `Nat` extension applies also to a side with a local. A guard as in `lazy_delta_nat` of engine R makes more unfolds on Init, because the delta of `Nat.add` then goes through the recursor.
                    let nat = true;
                    if c <= 0 {
                        x = self.v_delta(x, nat);
                    }
                    if c >= 0 {
                        y = self.v_delta(y, nat);
                    }
                }
                let t1 = self.vs.stats.try_stops;
                if !self.vs.bad && (x == y || self.v_try_struct(x, y, d)) {
                    found = true;
                    done = true;
                }
                if self.vs.stats.try_stops != t1 {
                    gx = x;
                    gy = y;
                }
            }
        }
        if found {
            return !self.vs.bad;
        }
        if self.vs.bad {
            return false;
        }
        // Projections whose structure reduces with delta, as `lazy_delta_proj_reduction` of engine R. The other sides keep their form: engine R does no full `whnf` here, and a full `whnf` of `Nat.succ (x + 32767)` with a local `x` makes a chain of `Nat.succ` as long as the literal.
        let nat = !self.vs.a.is_open(x) && !self.vs.a.is_open(y);
        let x2 = self.v_proj_delta(x, nat);
        let y2 = self.v_proj_delta(y, nat);
        if self.vs.bad {
            return false;
        }
        // As in `is_def_eq_whnf` of engine R, a side that changes starts the equality again.
        if x2 != x || y2 != y {
            return self.v_eq(x2, y2, d);
        }
        // The last compare of this pair stopped on the bound of `v_try_struct`, and no side unfolds. So the false of that compare is not a result, and the compare runs again with the bound of `v_retry_struct` (spec perf/19.31).
        if x == gx && y == gy && self.v_retry_struct(x, y, d) {
            return !self.vs.bad;
        }
        if self.vs.bad {
            return false;
        }
        self.v_eq_eta(x2, y2, d)
            || self.v_eq_eta(y2, x2, d)
            || self.v_eq_nat_ctor(x2, y2, d)
            || self.v_eq_nat_ctor(y2, x2, d)
            || self.v_eq_eta_struct(x2, y2, d)
            || self.v_eq_eta_struct(y2, x2, d)
            || self.v_eq_unit_like(x2, y2, d)
    }

    /// The offset rule (row O11 of spec 05.7.3), as `conv_offset` of engine F: true if `a` is `x + k` and `b` is `y + k` for the same literal `k > 0`, and `x` and `y` are equal. Without this rule, engine V compares `x + 2035` and `y + 2035` with one unfold of `Nat.add` for each unit of the literal, and it stops at the limit of the depth.
    fn v_eq_offset(&mut self, a: VId, b: VId, d: u32) -> bool {
        let on = self.pin_on(PIN_NAT) && self.pin_on(1);
        if !on || !self.v_offset_head(a) || !self.v_offset_head(b) {
            return false;
        }
        let (xa, ka) = self.v_nat_offset(a, OFFSET_DEPTH);
        let (xb, kb) = self.v_nat_offset(b, OFFSET_DEPTH);
        if self.vs.bad || xa == VId::NONE || xb == VId::NONE || ka != kb || ka == 0 {
            return false;
        }
        self.v_eq(xa, xb, d)
    }

    /// True if `v` is an addition of type `Nat` or `Nat.succ x`, with no evaluation of an argument, as `offset_head` of engine F.
    fn v_offset_head(&mut self, v: VId) -> bool {
        let (c, ls, sp) = match self.vs.a.node(v) {
            VNode::Neu(VHead::Const(c, ls), sp) => (c, ls, sp),
            _ => return false,
        };
        let n = self.vs.a.spine_len(sp);
        if c == self.b.nat_succ {
            return n == 1;
        }
        if c == self.b.nat_op_names[0] {
            return ls == self.st.level_list_empty() && n == 2;
        }
        let hadd = c == self.b.hadd_hadd && n == 6;
        let add = c == self.b.add_add && n == 4;
        if !hadd && !add {
            return false;
        }
        let t = self.vs.a.spine_arg(sp, 0);
        self.v_is_nat_type(t)
    }

    /// True if `t` is the type `Nat`, with no evaluation.
    fn v_is_nat_type(&mut self, t: VId) -> bool {
        match self.vs.a.node(t) {
            VNode::Neu(VHead::Const(c, _), sp) => c == self.b.nat && sp == VSpine::NIL,
            VNode::Susp(e, _, _) => matches!(self.st.node(e), Expr::Const(c, _) if c == self.b.nat),
            _ => false,
        }
    }

    /// The offset view of `v` (row O11 of spec 05.7.3), as `nat_offset` of engine F: a base `x` and a number `k` such that `v` is `Nat.succ` applied `k` times to `x`. The base is `VId::NONE` if `v` is the literal `k`. The view unfolds `HAdd.hAdd`, `Add.add` and `OfNat.ofNat`, reduces projections, and peels `Nat.add x n` if the view of `n` at depth `depth - 1` is a literal. Below the top, the view also unfolds the other definitions that are not a `Nat` operation. The view does at most `OFFSET_STEPS` steps.
    fn v_nat_offset(&mut self, v: VId, depth: u32) -> (VId, u64) {
        let mut w = v;
        let mut k: u64 = 0;
        let mut lit = false;
        let mut go = true;
        let mut steps = 0;
        while go && steps < OFFSET_STEPS && !self.vs.bad {
            steps += 1;
            w = self.v_force(w);
            let step = self.v_offset_step(w, depth, k);
            match step {
                OffsetStep::Next(w2, k2) => {
                    w = w2;
                    k = k2;
                }
                OffsetStep::Lit(k2) => {
                    k = k2;
                    lit = true;
                    go = false;
                }
                OffsetStep::Stop => go = false,
            }
        }
        if lit { (VId::NONE, k) } else { (w, k) }
    }

    /// One step of `v_nat_offset` on `w` with the offset `k`.
    fn v_offset_step(&mut self, w: VId, depth: u32, k: u64) -> OffsetStep {
        let (c, ls, sp) = match self.vs.a.node(w) {
            VNode::Neu(VHead::Const(c, ls), sp) => (c, ls, sp),
            VNode::Neu(VHead::Proj(..), _) => {
                let p = self.v_proj_whnf(w);
                if p == VId::NONE {
                    return OffsetStep::Stop;
                }
                return OffsetStep::Next(self.v_whnf_core(p), k);
            }
            VNode::Lit(Literal::Nat(_)) | VNode::Big(_) => {
                let r = match self.v_nat_of(w) {
                    Some(r) => r,
                    None => return OffsetStep::Stop,
                };
                let zero = rulean_nat::Nat::zero();
                let x = self.v_nat_ref(r, &zero).to_u64();
                return match x {
                    Some(x) => match k.checked_add(x) {
                        Some(s) => OffsetStep::Lit(s),
                        None => OffsetStep::Stop,
                    },
                    None => OffsetStep::Stop,
                };
            }
            _ => return OffsetStep::Stop,
        };
        let n = self.vs.a.spine_len(sp);
        if c == self.b.nat_zero && sp == VSpine::NIL {
            return OffsetStep::Lit(k);
        }
        if c == self.b.nat_succ && n == 1 {
            return match k.checked_add(1) {
                Some(s) => OffsetStep::Next(self.vs.a.spine_arg(sp, 0), s),
                None => OffsetStep::Stop,
            };
        }
        if c == self.b.nat_op_names[0] && ls == self.st.level_list_empty() && n == 2 {
            if depth == 0 {
                return OffsetStep::Stop;
            }
            let (x, m) = self.v_nat_offset(self.vs.a.spine_arg(sp, 1), depth - 1);
            return match (x == VId::NONE, k.checked_add(m)) {
                (true, Some(s)) => OffsetStep::Next(self.vs.a.spine_arg(sp, 0), s),
                _ => OffsetStep::Stop,
            };
        }
        let unfold = c == self.b.hadd_hadd
            || c == self.b.add_add
            || c == self.b.of_nat_of_nat
            || (depth < OFFSET_DEPTH && self.nat_op_name_index(c) >= self.b.nat_op_names.len());
        if unfold && self.v_height(w) > 0 {
            return OffsetStep::Next(self.v_delta(w, false), k);
        }
        OffsetStep::Stop
    }

    /// `whnf_core` of the field of a projection `v` whose structure reduces to a constructor application with delta. Else `v`.
    fn v_proj_delta(&mut self, v: VId, nat: bool) -> VId {
        let p = self.v_proj_whnf(v);
        if self.vs.bad {
            return v;
        }
        if p != VId::NONE {
            return self.v_whnf_core(p);
        }
        if !nat {
            return v;
        }
        let n = self.v_nat_step(v);
        if n == VId::NONE || self.vs.bad { v } else { n }
    }

    /// True if `a` is a string literal, `b` is `String.ofList` applied to one argument, and the constructor form of `a` is equal to `b`.
    fn v_eq_str(&mut self, a: VId, b: VId, d: u32) -> bool {
        if !matches!(self.vs.a.node(a), VNode::Lit(Literal::Str(_))) {
            return false;
        }
        let ok = match self.vs.a.node(b) {
            VNode::Neu(VHead::Const(c, ls), sp) => {
                c == self.b.string_of_list
                    && ls == self.st.level_list_empty()
                    && self.vs.a.spine_len(sp) == 1
            }
            _ => false,
        };
        if !ok {
            return false;
        }
        let w = self.v_str_whnf(a);
        w != a && !self.vs.bad && self.v_eq(w, b, d)
    }

    /// Proof irrelevance (spec perf/19.8 step 4). It gives 0 if `a` is not a proof. If `a` is a proof, it gives 1 if the types of `a` and `b` are equal, and 2 if not. A proof and a value with a different type are not equal, so 2 is a result and not a stop.
    fn v_proof_irrel(&mut self, a: VId, b: VId, d: u32) -> u32 {
        let ta = self.v_type(a, d);
        if self.vs.bad || !self.v_is_prop(ta, d) {
            return 0;
        }
        let tb = self.v_type(b, d);
        if !self.vs.bad && self.v_eq(ta, tb, d) {
            1
        } else {
            2
        }
    }

    /// True if the value `v` in weak head normal form without delta is not a proof, from its form and the declared types of the constants only. A false result means "not known". A sort, a pi type and a literal are types or data. An application of a constant `c` to `k` arguments is not a proof if the type of `c` after `k` binders is a sort, or an application of a constant whose type ends in a sort that is not zero for each value of the level parameters. A local with no arguments is not a proof by the same test on its type.
    fn v_not_proof(&mut self, v: VId) -> bool {
        match self.vs.a.node(v) {
            VNode::Sort(_) | VNode::Pi(..) | VNode::Lit(_) | VNode::Big(_) => true,
            VNode::Neu(VHead::Const(c, _), sp) => {
                let k = self.vs.a.spine_len(sp);
                match self.v_strip_pis(c, k) {
                    Some(r) => self.v_type_term_not_prop(r),
                    None => false,
                }
            }
            VNode::Neu(VHead::Local(_, ty, _), sp) if sp == VSpine::NIL => {
                let t = self.vs.a.memo(ty, Slot::Force);
                let t = if t != VId::NONE { t } else { ty };
                match self.vs.a.node(t) {
                    VNode::Sort(_) => true,
                    VNode::Neu(VHead::Const(c, _), tsp) => {
                        let k = self.vs.a.spine_len(tsp);
                        match self.v_strip_pis(c, k) {
                            Some(r) => self.v_sort_not_zero(r),
                            None => false,
                        }
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// True if the term `r`, the type of a value after its arguments, shows that the value is not a proof: `r` is a sort, or `r` is an application of a constant whose type after the arguments of `r` is a sort that is not zero.
    fn v_type_term_not_prop(&mut self, r: ExprId) -> bool {
        match self.st.node(r) {
            Expr::Sort(_) => true,
            _ => {
                let h = expr::app_fn(&self.st, r);
                match self.st.node(h) {
                    Expr::Const(c, _) => {
                        let k = expr::app_num_args(&self.st, r) as u32;
                        match self.v_strip_pis(c, k) {
                            Some(t) => self.v_sort_not_zero(t),
                            None => false,
                        }
                    }
                    _ => false,
                }
            }
        }
    }

    /// True if the term `t` is a sort whose level is not zero for each value of the level parameters.
    fn v_sort_not_zero(&self, t: ExprId) -> bool {
        match self.st.node(t) {
            Expr::Sort(l) => level::is_not_zero(&self.st, l),
            _ => false,
        }
    }

    /// The declared type of the constant `c` after `k` pi binders, or `None` if `c` is unknown or its type has fewer than `k` pi binders at the head.
    fn v_strip_pis(&mut self, c: rulean_store::NameId, k: u32) -> Option<ExprId> {
        let s = self.env.find(c);
        if s == 0 {
            return None;
        }
        let mut t = self.env.at(s).ty;
        let mut i = 0;
        let mut ok = true;
        while ok && i < k {
            match self.st.node(t) {
                Expr::Pi(b) => t = b.body,
                _ => ok = false,
            }
            i += 1;
        }
        if ok { Some(t) } else { None }
    }

    /// One delta step of lazy delta: the `Nat` extension if `nat` is true and it applies, else the unfold of the head. Then `whnf_core`. The `Nat` extension comes only in the step of the side that lazy delta unfolds, as in engine F (`conv_delta`).
    fn v_delta(&mut self, v: VId, nat: bool) -> VId {
        let n = if nat { self.v_nat_step(v) } else { VId::NONE };
        let u = if n != VId::NONE { n } else { self.v_unfold(v) };
        self.v_whnf_core(u)
    }

    /// True if `a` and `b` are neutral values with the same constant head.
    fn v_same_head(&mut self, a: VId, b: VId) -> bool {
        match (self.vs.a.node(a), self.vs.a.node(b)) {
            (VNode::Neu(VHead::Const(c1, _), _), VNode::Neu(VHead::Const(c2, _), _)) => c1 == c2,
            _ => false,
        }
    }

    /// True if an argument of the neutral value `v` is the value `w`, with no evaluation. A suspended argument is read by its forced value if it has one.
    fn v_spine_holds(&mut self, v: VId, w: VId) -> bool {
        let sp = match self.vs.a.node(v) {
            VNode::Neu(_, sp) => sp,
            _ => return false,
        };
        let n = self.vs.a.spine_len(sp);
        let mut i = 0;
        let mut found = false;
        while !found && i < n {
            let a = self.vs.a.spine_arg(sp, i);
            let m = self.vs.a.memo(a, Slot::Force);
            found = a == w || m == w;
            i += 1;
        }
        found
    }

    /// True if `v` is an application of a binary `Nat` operation that waits (row O10 of spec 05.7.3): an argument is not a literal without delta, so the `Nat` extension must unfold it. The check evaluates no argument.
    fn v_nat_waits(&mut self, v: VId) -> bool {
        let (c, sp) = match self.vs.a.node(v) {
            VNode::Neu(VHead::Const(c, _), sp) => (c, sp),
            _ => return false,
        };
        if !self.pin_on(PIN_NAT)
            || self.vs.a.spine_len(sp) != 2
            || self.nat_op_name_index(c) >= self.b.nat_op_names.len()
        {
            return false;
        }
        let a1 = self.vs.a.spine_arg(sp, 0);
        let a2 = self.vs.a.spine_arg(sp, 1);
        self.v_arg_waits(a1) || self.v_arg_waits(a2)
    }

    /// True if the argument `a` of a `Nat` operation needs delta to be a literal: an application of a constant, or a projection. A suspended argument that is not evaluated yet is read by its term.
    fn v_arg_waits(&mut self, a: VId) -> bool {
        let m = self.vs.a.memo(a, Slot::Force);
        let w = if m != VId::NONE { m } else { a };
        match self.vs.a.node(w) {
            VNode::Neu(VHead::Proj(..), _) => true,
            VNode::Neu(VHead::Const(..), _) => self.v_height(w) > 0,
            VNode::Susp(e, _, _) => matches!(
                self.st.node(expr::app_fn(&self.st, e)),
                Expr::Const(..) | Expr::Proj(..)
            ),
            _ => false,
        }
    }

    /// The definitional height of the head of `v` plus 1, for a definition or a theorem that can unfold. 0 if `v` cannot unfold. A theorem and an opaque hint get 1.
    fn v_height(&mut self, v: VId) -> u32 {
        let (c, ls) = match self.vs.a.node(v) {
            VNode::Neu(VHead::Const(c, ls), _) => (c, ls),
            _ => return 0,
        };
        let s = self.env.find(c);
        if s == 0 {
            return 0;
        }
        let info = self.env.at(s);
        if info.value().is_none() || info.lparams.len() != self.st.level_list_items(ls).len() {
            self.note_lazy(s);
            return 0;
        }
        match info.hints() {
            Hints::Regular(h) => h.saturating_add(2),
            Hints::Abbrev => u32::MAX,
            Hints::Opaque => 1,
        }
    }

    /// Eta: `a` is a lambda and `b` is a neutral value, and the body of `a` under a local is equal to `b` applied to the local.
    fn v_eq_eta(&mut self, a: VId, b: VId, d: u32) -> bool {
        let (dom, clo) = match self.vs.a.node(a) {
            VNode::Lam(dom, clo) => (dom, clo),
            _ => return false,
        };
        match self.vs.a.node(b) {
            VNode::Neu(..) => {}
            _ => return false,
        }
        let x = self.v_local(d, dom);
        let ba = self.v_inst_any(clo, x, d + 1);
        let bb = self.v_apply(b, x);
        self.v_eq(ba, bb, d + 1)
    }

    /// A `Nat` literal `a` and a constructor application `b` of `Nat`: the literal as a constructor application is equal to `b`, as `is_def_eq_offset` of engine R.
    fn v_eq_nat_ctor(&mut self, a: VId, b: VId, d: u32) -> bool {
        if !self.pin_on(PIN_NAT) {
            return false;
        }
        let x = match self.vs.a.node(a) {
            VNode::Lit(Literal::Nat(_)) | VNode::Big(_) => self.v_nat_of(a),
            _ => None,
        };
        let x = match x {
            Some(x) => x,
            None => return false,
        };
        // The literal is compared with the argument of `Nat.succ` directly. A compare of the constructor form `Nat.succ (n - 1)` with `b` does not end when `b` is `Nat.zero`: `v_whnf_core` folds the constructor form back into the literal `n`, and the compare comes back here with the same two values until the depth limit.
        let (c, sp) = match self.vs.a.node(b) {
            VNode::Neu(VHead::Const(c, _), sp) => (c, sp),
            _ => return false,
        };
        let n = self.vs.a.spine_len(sp);
        let zero = Nat::zero();
        let is_zero = self.v_nat_ref(x, &zero).is_zero();
        if c == self.b.nat_zero && n == 0 {
            return is_zero;
        }
        if c != self.b.nat_succ || n != 1 || is_zero {
            return false;
        }
        let p = self.v_nat_ref(x, &zero).sub(&Nat::from_u64(1));
        let pv = self.v_nat_lit(p);
        let y = self.vs.a.spine_arg(sp, 0);
        !self.vs.bad && self.v_eq(pv, y, d)
    }

    /// Structure eta (`try_eta_struct_core`): `b` is a full application of the constructor of a structure, `a` has the same type, and each projection of `a` is equal to the field of `b`.
    fn v_eq_eta_struct(&mut self, a: VId, b: VId, d: u32) -> bool {
        let (c, sp) = match self.vs.a.node(b) {
            VNode::Neu(VHead::Const(c, _), sp) => (c, sp),
            _ => return false,
        };
        let (induct, np, nf) = match self.ctor_shape(c) {
            Some(x) => x,
            None => return false,
        };
        if self.vs.a.spine_len(sp) != np + nf || !self.v_struct_like(induct) {
            return false;
        }
        let ta = self.v_type(a, d);
        let tb = self.v_type(b, d);
        if self.vs.bad || !self.v_eq(ta, tb, d) {
            return false;
        }
        let mut ok = true;
        let mut i = 0;
        while ok && i < nf {
            let p = self.v_proj(induct, i, a);
            let f = self.vs.a.spine_arg(sp, np + i);
            ok = !self.vs.bad && self.v_eq(p, f, d);
            i += 1;
        }
        ok && !self.vs.bad
    }

    /// Two values of a structure with one constructor and no fields (`is_def_eq_unit_like`): their types are equal.
    fn v_eq_unit_like(&mut self, a: VId, b: VId, d: u32) -> bool {
        let ta = self.v_type(a, d);
        if self.vs.bad {
            return false;
        }
        let w = self.v_whnf(ta);
        if self.vs.bad {
            return false;
        }
        let n = match self.vs.a.node(w) {
            VNode::Neu(VHead::Const(n, _), _) => n,
            _ => return false,
        };
        if !self.v_struct_like(n) {
            return false;
        }
        let nf = match self.v_first_ctor(n) {
            Some(c) => match self.ctor_shape(c) {
                Some((_, _, f)) => f,
                None => return false,
            },
            None => return false,
        };
        if nf != 0 {
            return false;
        }
        let tb = self.v_type(b, d);
        !self.vs.bad && self.v_eq(w, tb, d)
    }

    /// `v_eq_struct` before an unfold, with a work count of at most `TRY_WORK`. If a side can unfold, this compare is a guess: if it fails, the unfold finds the equality. So a stop of engine V on this bound gives false, and the check goes on. If no side unfolds after the stop, `v_eq_core` compares the pair again with `v_retry_struct`. The work of the compare counts in the work of the check, so each check still ends. Without this bound, the compare of `eqA 600 x y` and `Nat.beq x y` in `false && _` on the Arena test `perf/short-circuit-and` uses the full budget, and engine V declines.
    fn v_try_struct(&mut self, a: VId, b: VId, d: u32) -> bool {
        let end = self.vs.work_end;
        let cap = self.vs.stats.work() + TRY_WORK;
        if cap < end {
            self.vs.work_end = cap;
        }
        let depth = self.vs.depth;
        let rdepth = self.vs.rdepth;
        let n = self.vs.stk.len();
        let r = self.v_eq_struct(a, b, d);
        let hit = self.vs.work_end != end && self.vs.stats.work() > self.vs.work_end;
        self.vs.work_end = end;
        if self.vs.bad && hit {
            // A memo entry is written only when no stop happened before it, so the memos stay valid.
            self.vs.bad = false;
            self.vs.depth = depth;
            self.vs.rdepth = rdepth;
            self.vs.stk.truncate(n);
            self.vs.stats.try_stops += 1;
            return false;
        }
        r && !self.vs.bad
    }

    /// `v_eq_struct` again after a stop of `v_try_struct`, with a work count of at most `RETRY_WORK` and an arena growth of at most `RETRY_BYTES`. A stop on these bounds stops the check, because the false of the compare is not a result. Then engine R checks the declaration, which is faster than engine V on a long closed computation (spec perf/19.31).
    fn v_retry_struct(&mut self, a: VId, b: VId, d: u32) -> bool {
        let end = self.vs.work_end;
        let cap = self.vs.stats.work() + RETRY_WORK;
        if cap < end {
            self.vs.work_end = cap;
        }
        let bytes = self.vs.bytes_end;
        let bcap = self.vs.a.live_bytes() + RETRY_BYTES;
        if bcap < bytes {
            self.vs.bytes_end = bcap;
        }
        let w0 = self.vs.stats.work();
        let r = self.v_eq_struct(a, b, d);
        let w = self.vs.stats.work() - w0;
        if w > self.vs.stats.rw[0] {
            self.vs.stats.rw[0] = w;
            let (ha, la) = match self.vs.a.node(a) {
                VNode::Neu(VHead::Const(c, _), sp) => (u64::from(c.0), self.vs.a.spine_len(sp) as u64),
                VNode::Neu(_, sp) => (u64::MAX, self.vs.a.spine_len(sp) as u64),
                _ => (u64::MAX - 1, 0),
            };
            let (hb, lb) = match self.vs.a.node(b) {
                VNode::Neu(VHead::Const(c, _), sp) => (u64::from(c.0), self.vs.a.spine_len(sp) as u64),
                VNode::Neu(_, sp) => (u64::MAX, self.vs.a.spine_len(sp) as u64),
                _ => (u64::MAX - 1, 0),
            };
            self.vs.stats.rw[1] = ha;
            self.vs.stats.rw[2] = hb;
            self.vs.stats.rw[3] = la;
            self.vs.stats.rw[4] = lb;
            self.vs.stats.rw[5] = u64::from(r);
        }
        self.vs.work_end = end;
        self.vs.bytes_end = bytes;
        r && !self.vs.bad
    }

    /// The compare of the structure of two values in weak head normal form without delta.
    fn v_eq_struct(&mut self, a: VId, b: VId, d: u32) -> bool {
        match (self.vs.a.node(a), self.vs.a.node(b)) {
            (VNode::Sort(l1), VNode::Sort(l2)) => {
                level::is_equivalent(&mut self.st, &mut self.lc, l1, l2)
            }
            (VNode::Pi(d1, c1), VNode::Pi(d2, c2)) => self.v_eq_binder(d1, c1, d2, c2, d),
            (VNode::Lam(d1, c1), VNode::Lam(d2, c2)) => self.v_eq_binder(d1, c1, d2, c2, d),
            (VNode::Neu(h1, s1), VNode::Neu(h2, s2)) => {
                self.vs.a.spine_len(s1) == self.vs.a.spine_len(s2)
                    && self.v_eq_head(h1, h2, d)
                    && self.v_eq_spine(s1, s2, d)
            }
            (
                VNode::Lit(Literal::Nat(_)) | VNode::Big(_),
                VNode::Lit(Literal::Nat(_)) | VNode::Big(_),
            ) => self.v_nat_lit_eq(a, b) == Some(true),
            (VNode::Lit(Literal::Str(s1)), VNode::Lit(Literal::Str(s2))) => {
                self.st.str_bytes(s1) == self.st.str_bytes(s2)
            }
            _ => false,
        }
    }

    /// Two binders: the domains, then the bodies under the canonical local of the first domain.
    fn v_eq_binder(&mut self, d1: VId, c1: VClo, d2: VId, c2: VClo, d: u32) -> bool {
        if !self.v_eq(d1, d2, d) {
            return false;
        }
        if c1 == c2 {
            return true;
        }
        // Two bodies that are the same term after the substitution need no eval (spec perf/19.21).
        if c1.typed == c2.typed
            && self.v_same_body(c1.body, c1.env, c1.sub, c2.body, c2.env, c2.sub)
        {
            return true;
        }
        let x = self.v_local(d, d1);
        let b1 = self.v_inst_any(c1, x, d + 1);
        let b2 = self.v_inst_any(c2, x, d + 1);
        self.v_eq(b1, b2, d + 1)
    }

    fn v_eq_head(&mut self, h1: VHead, h2: VHead, d: u32) -> bool {
        match (h1, h2) {
            (VHead::Local(..), VHead::Local(..)) => h1 == h2,
            (VHead::Const(c1, l1), VHead::Const(c2, l2)) => {
                c1 == c2 && (l1 == l2 || self.is_def_eq_levels(l1, l2))
            }
            (VHead::Proj(s1, i1, w1), VHead::Proj(s2, i2, w2)) => {
                s1 == s2 && i1 == i2 && self.v_eq(w1, w2, d)
            }
            _ => false,
        }
    }

    /// The arguments of two spines of the same length, from the last argument to the first.
    fn v_eq_spine(&mut self, s1: VSpine, s2: VSpine, d: u32) -> bool {
        if s1 == s2 {
            return true;
        }
        let mut i = self.vs.a.spine_len(s1);
        let mut ok = true;
        while ok && i > 0 {
            i -= 1;
            let a = self.vs.a.spine_arg(s1, i);
            let b = self.vs.a.spine_arg(s2, i);
            ok = self.v_eq(a, b, d);
        }
        ok
    }
}

/// One step of the offset view (`v_nat_offset`).
enum OffsetStep {
    /// The next value and the new offset.
    Next(VId, u64),
    /// The value is the literal with this offset.
    Lit(u64),
    /// The view stops at this value.
    Stop,
}
