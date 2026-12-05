//! Engine R: definitional equality (spec 05.7).
//!
//! This module is a transcription of `is_def_eq_core` and its helpers in `type_checker.cpp` of the official kernel v4.35.0. The order of the steps is the same as the order in the official function, because the order changes which terms the checker unfolds.

use alloc::vec::Vec;
use rulean_store::{Base, Expr, ExprId, LevelListId, Literal, NameId, Tier};

use crate::conv::Engine;
use crate::env::{ConstKind, compare_hints};
use crate::expr;
use crate::level;
use crate::pin::{PIN_NAT, PIN_STRING};
use crate::session::S_SUCCESS;
use crate::source::Source;
use crate::tc::{Checker, LBool, to_lbool};
use crate::trace::Rule;

use rulean_format::Hints;

/// The number of steps of `lazy_delta_reduction` before `ground_cmp` runs.
const G_CMP_AFTER: u32 = 16;

/// The head kinds of `certain_ne`.
const HK_NONE: u32 = 0;
const HK_FVAR: u32 = 1;
const HK_REC: u32 = 2;
const HK_PROJ: u32 = 3;
const HK_CTOR: u32 = 4;
const HK_LIT: u32 = 5;

/// The depth of the argument search of `certain_ne`.
const NE_DEPTH: u32 = 3;

/// The result of one step of lazy delta reduction (`reduction_status`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Status {
    Continue,
    Unknown,
    Equal,
    Diff,
}

impl<S: Source<B>, B: Base> Checker<S, B> {
    // The caches. The key is the pair in the order of the hashes, as in the official kernel.

    fn pair_seen(&self, success: bool, t: ExprId, s: ExprId) -> bool {
        let m = if success {
            &self.c_success
        } else {
            &self.c_failure
        };
        let ht = self.st.hash(t);
        let hs = self.st.hash(s);
        if ht < hs {
            m.contains(t.0, s.0)
        } else if ht > hs {
            m.contains(s.0, t.0)
        } else {
            m.contains(t.0, s.0) || m.contains(s.0, t.0)
        }
    }

    /// True if the session has the success of the pair. A hit also goes into the success cache of the declaration.
    fn sess_seen(&mut self, t: ExprId, s: ExprId) -> bool {
        if !self.sess_key_local(t)
            || !self.sess_key_local(s)
            || t.tier() != Tier::Frozen
            || s.tier() != Tier::Frozen
        {
            return false;
        }
        let ht = self.st.hash(t);
        let hs = self.st.hash(s);
        let found = if ht < hs {
            self.sess_get(S_SUCCESS, t.0, s.0).is_some()
        } else if ht > hs {
            self.sess_get(S_SUCCESS, s.0, t.0).is_some()
        } else {
            self.sess_get(S_SUCCESS, t.0, s.0).is_some()
                || self.sess_get(S_SUCCESS, s.0, t.0).is_some()
        };
        if found {
            let (a, b) = if ht <= hs { (t, s) } else { (s, t) };
            self.c_success.put(a.0, b.0, 1);
        }
        found
    }

    fn pair_put(&mut self, success: bool, t: ExprId, s: ExprId) {
        let (a, b) = if self.st.hash(t) <= self.st.hash(s) {
            (t, s)
        } else {
            (s, t)
        };
        if success {
            self.c_success.put(a.0, b.0, 1);
            if !self.bad() && self.sess_key_local(a) && self.sess_key_local(b) {
                self.sess.note(S_SUCCESS, a.0, b.0, 1);
            }
        } else {
            self.c_failure.put(a.0, b.0, 1);
        }
    }

    // Levels.

    /// `is_def_eq` on two level lists: the same length and equivalent items.
    pub(crate) fn is_def_eq_levels(&mut self, a: LevelListId, b: LevelListId) -> bool {
        // The same handle is the same list, and the check needs no copy of the levels (spec perf/04.3 A9).
        if a == b {
            return true;
        }
        let la = self.take_levels(a);
        let lb = self.take_levels(b);
        let r = level::is_equivalent_list(&mut self.st, &mut self.lc, &la, &lb);
        self.give_levels(la);
        self.give_levels(lb);
        r
    }

    /// The level list of a constant. The caller has checked that `e` is a constant.
    fn const_levels(&self, e: ExprId) -> LevelListId {
        match self.st.node(e) {
            Expr::Const(_, ls) => ls,
            _ => self.st.level_list_empty(),
        }
    }

    // The easy cases.

    /// One binder of `is_def_eq_binding`. It checks the domains, pushes the free variable or the placeholder, and gives the bodies. The first value is false if the domains are not equal.
    fn binding_step(
        &mut self,
        t: ExprId,
        s: ExprId,
        subst: &mut Vec<ExprId>,
    ) -> (bool, ExprId, ExprId) {
        let pair = match (self.st.node(t), self.st.node(s)) {
            (Expr::Lam(a), Expr::Lam(b)) => (a, b),
            (Expr::Pi(a), Expr::Pi(b)) => (a, b),
            _ => return (false, t, s),
        };
        let (tb, sb) = pair;
        let mut var_s_type: Option<ExprId> = None;
        if !self.eq(tb.dom, sb.dom) {
            let vs = self.instantiate_rev(sb.dom, subst);
            let vt = self.instantiate_rev(tb.dom, subst);
            var_s_type = Some(vs);
            if !self.is_def_eq(vt, vs) {
                return (false, t, s);
            }
        }
        if expr::has_loose_bvars(&self.st, tb.body) || expr::has_loose_bvars(&self.st, sb.body) {
            let ty = match var_s_type {
                Some(v) => v,
                None => self.instantiate_rev(sb.dom, subst),
            };
            let fv = self.mk_local(sb.name, sb.info, ty, None);
            subst.push(fv);
        } else {
            subst.push(self.dummy);
        }
        (true, tb.body, sb.body)
    }

    /// `is_def_eq_binding`: the domains and the bodies of two binders of the same kind, for all the binders of that kind at the head.
    fn is_def_eq_binding(&mut self, t0: ExprId, s0: ExprId) -> bool {
        let mark = self.enter_scope();
        let r = self.is_def_eq_binding_in(t0, s0);
        self.leave_scope(mark);
        r
    }

    /// The body of `is_def_eq_binding`. The free variables that it makes stay in scope.
    fn is_def_eq_binding_in(&mut self, t0: ExprId, s0: ExprId) -> bool {
        let lam = self.is_lambda(t0);
        let mut t = t0;
        let mut s = s0;
        let mut subst = self.take_vec();
        let mut ok = true;
        let mut walking = true;
        while ok && walking && !self.bad() {
            let (k, t1, s1) = self.binding_step(t, s, &mut subst);
            ok = k;
            t = t1;
            s = s1;
            walking = if lam {
                self.is_lambda(t) && self.is_lambda(s)
            } else {
                self.is_pi(t) && self.is_pi(s)
            };
        }
        let mut r = false;
        if ok && !self.bad() {
            let ti = self.instantiate_rev(t, &subst);
            let si = self.instantiate_rev(s, &subst);
            r = self.is_def_eq(ti, si);
        }
        self.give_vec(subst);
        r
    }

    /// `quick_is_def_eq`.
    fn quick_is_def_eq(&mut self, t: ExprId, s: ExprId) -> LBool {
        if self.eq(t, s) || self.pair_seen(true, t, s) || self.sess_seen(t, s) {
            self.known_pair = (t, s);
            return LBool::True;
        }
        match (self.st.node(t), self.st.node(s)) {
            (Expr::Lam(_), Expr::Lam(_)) | (Expr::Pi(_), Expr::Pi(_)) => {
                to_lbool(self.is_def_eq_binding(t, s))
            }
            (Expr::Sort(a), Expr::Sort(b)) => {
                to_lbool(level::is_equivalent(&mut self.st, &mut self.lc, a, b))
            }
            (Expr::Lit(a), Expr::Lit(b)) => to_lbool(self.lit_eq(a, b)),
            _ => LBool::Undef,
        }
    }

    fn lit_eq(&self, a: Literal, b: Literal) -> bool {
        match (a, b) {
            (Literal::Nat(x), Literal::Nat(y)) => x == y || self.st.nat(x).beq(self.st.nat(y)),
            (Literal::Str(x), Literal::Str(y)) => {
                x == y || self.st.str_bytes(x) == self.st.str_bytes(y)
            }
            _ => false,
        }
    }

    /// `is_def_eq_args`: the arguments from the last one to the first one.
    fn is_def_eq_args(&mut self, t0: ExprId, s0: ExprId) -> bool {
        let mut t = t0;
        let mut s = s0;
        let mut ok = true;
        while ok && self.is_app(t) && self.is_app(s) {
            let a = self.app_arg(t);
            let b = self.app_arg(s);
            if self.is_def_eq(a, b) {
                t = self.app_fn1(t);
                s = self.app_fn1(s);
            } else {
                ok = false;
            }
        }
        ok && !self.is_app(t) && !self.is_app(s)
    }

    // Eta.

    /// `try_eta_expansion_core`: `fun x => b =?= s` by `fun x => s x`.
    fn try_eta_expansion_core(&mut self, t: ExprId, s: ExprId) -> bool {
        if !self.is_lambda(t) || self.is_lambda(s) {
            return false;
        }
        let ty = self.infer(s);
        let s_type = self.whnf(ty);
        if self.bad() {
            return false;
        }
        let b = match self.st.node(s_type) {
            Expr::Pi(b) => b,
            _ => return false,
        };
        let v = self.st.mk_bvar(0);
        let sv = self.st.mk_app(s, v);
        let new_s = self.st.mk_lam(b.name, b.info, b.dom, sv);
        self.is_def_eq(t, new_s)
    }

    fn try_eta_expansion(&mut self, t: ExprId, s: ExprId) -> bool {
        self.try_eta_expansion_core(t, s) || self.try_eta_expansion_core(s, t)
    }

    /// `try_eta_struct_core`: `t =?= mk t.1 ... t.n`.
    fn try_eta_struct_core(&mut self, t: ExprId, s: ExprId) -> bool {
        let f = expr::app_fn(&self.st, s);
        let n = match self.st.node(f) {
            Expr::Const(n, _) => n,
            _ => return false,
        };
        if self.get_const(n, s) == 0 {
            return false;
        }
        let (induct, nparams, nfields) = match self.ctor_shape(n) {
            Some(x) => x,
            None => return false,
        };
        let n_args = expr::app_num_args(&self.st, s);
        let nargs = (nparams + nfields) as usize;
        // With `eta_partial_ctor` (lean4#15373), a constructor application with too few arguments is also allowed.
        if n_args > nargs || (n_args < nargs && !self.flags.eta_partial_ctor) {
            return false;
        }
        if !self.is_non_rec_structure(induct, s) {
            return false;
        }
        let tt = self.infer(t);
        let st = self.infer(s);
        if self.bad() || !self.is_def_eq(tt, st) {
            return false;
        }
        // The type of a partial constructor application is the rest of the constructor type, so it is a pi type with no `whnf`. Each binder gets a free variable, and both sides are applied to it.
        let mut s_args = self.take_vec();
        expr::app_args(&self.st, s, &mut s_args);
        let mut t = t;
        let mut s_type = st;
        let mut more = true;
        while more && s_args.len() < nargs && !self.bad() {
            if let Expr::Pi(b) = self.st.node(s_type) {
                let x = self.mk_local(b.name, b.info, b.dom, None);
                t = self.st.mk_app(t, x);
                s_args.push(x);
                s_type = self.instantiate1(b.body, x);
            } else {
                more = false;
            }
        }
        let mut ok = s_args.len() == nargs && !self.bad();
        let mut i = nparams as usize;
        while ok && i < s_args.len() {
            let p = self.st.mk_proj(induct, (i - nparams as usize) as u32, t);
            ok = self.is_def_eq(p, s_args[i]);
            i += 1;
        }
        self.give_vec(s_args);
        ok
    }

    fn try_eta_struct(&mut self, t: ExprId, s: ExprId) -> bool {
        self.try_eta_struct_core(t, s) || self.try_eta_struct_core(s, t)
    }

    /// `is_def_eq_app`: the same head and the same arguments.
    fn is_def_eq_app(&mut self, t: ExprId, s: ExprId) -> bool {
        if !self.is_app(t) || !self.is_app(s) {
            return false;
        }
        let mut t_args = self.take_vec();
        let mut s_args = self.take_vec();
        let tf = expr::app_args(&self.st, t, &mut t_args);
        let sf = expr::app_args(&self.st, s, &mut s_args);
        let mut ok = t_args.len() == s_args.len() && self.is_def_eq(tf, sf);
        // The pairs of atoms come first (spec perf/19.34). The result is the conjunction of the compares of the pairs, so the order does not change it, but an atom pair is cheap and can refute the compare before a pair that needs a long computation.
        let mut i = 0;
        while ok && i < t_args.len() {
            if self.atom_pair(t_args[i], s_args[i]) {
                ok = self.is_def_eq(t_args[i], s_args[i]);
            }
            i += 1;
        }
        i = 0;
        while ok && i < t_args.len() {
            if !self.atom_pair(t_args[i], s_args[i]) {
                ok = self.is_def_eq(t_args[i], s_args[i]);
            }
            i += 1;
        }
        self.give_vec(t_args);
        self.give_vec(s_args);
        ok
    }

    /// True if `t` and `s` are both a constant, a literal or a sort.
    fn atom_pair(&self, t: ExprId, s: ExprId) -> bool {
        let a = matches!(
            self.st.node(t),
            Expr::Const(..) | Expr::Lit(_) | Expr::Sort(_)
        );
        a && matches!(
            self.st.node(s),
            Expr::Const(..) | Expr::Lit(_) | Expr::Sort(_)
        )
    }

    /// True if `t` and `s` are applications of the same constructor with all its arguments. For such a pair, structure eta compares the types, which are the same inductive type applied to the parameters, and then the fields, so its result is the result of `is_def_eq_app`, and `is_def_eq_whnf` does not try it again.
    fn same_full_ctor(&mut self, t: ExprId, s: ExprId) -> bool {
        let f = expr::app_fn(&self.st, t);
        let g = expr::app_fn(&self.st, s);
        let (n, m) = match (self.st.node(f), self.st.node(g)) {
            (Expr::Const(n, _), Expr::Const(m, _)) => (n, m),
            _ => return false,
        };
        if n != m {
            return false;
        }
        match self.ctor_shape(n) {
            Some((_, nparams, nfields)) => {
                let k = (nparams + nfields) as usize;
                expr::app_num_args(&self.st, t) == k && expr::app_num_args(&self.st, s) == k
            }
            None => false,
        }
    }

    /// `is_def_eq_proof_irrel`: two proofs of the same proposition are equal.
    pub(crate) fn is_def_eq_proof_irrel(&mut self, t: ExprId, s: ExprId) -> LBool {
        let t_type = self.infer(t);
        if self.bad() || !self.is_prop(t_type) {
            return LBool::Undef;
        }
        let s_type = self.infer(s);
        if self.bad() {
            return LBool::Undef;
        }
        to_lbool(self.is_def_eq(t_type, s_type))
    }

    /// The proof irrelevance step of `is_def_eq_core`, with the trace note of an equal answer.
    fn proof_irrel_step(&mut self, t: ExprId, s: ExprId) -> LBool {
        let r = self.is_def_eq_proof_irrel(t, s);
        if r == LBool::True {
            let anon = self.st.anon();
            self.note(Rule::ProofIrrel, anon);
        }
        r
    }

    // Lazy delta reduction.

    /// `try_unfold_proj_app`.
    fn try_unfold_proj_app(&mut self, e: ExprId) -> Option<ExprId> {
        let f = expr::app_fn(&self.st, e);
        match self.st.node(f) {
            Expr::Proj(_) => {
                let n = self.whnf_core(e, false, false);
                if self.eq(n, e) { None } else { Some(n) }
            }
            _ => None,
        }
    }

    /// One delta step: `whnf_core(unfold_definition(e), false, true)`.
    fn delta_step(&mut self, e: ExprId) -> ExprId {
        match self.unfold_definition(e) {
            Some(u) => self.whnf_core(u, false, true),
            None => e,
        }
    }

    /// The unfold step of `lazy_delta_reduction_step` when both sides are delta terms.
    fn lazy_delta_both(
        &mut self,
        t: ExprId,
        s: ExprId,
        dt: u32,
        ds: u32,
    ) -> (Status, ExprId, ExprId) {
        let c = compare_hints(self.hints(dt), self.hints(ds));
        if c < 0 {
            return (Status::Continue, self.delta_step(t), s);
        }
        if c > 0 {
            return (Status::Continue, t, self.delta_step(s));
        }
        let regular = matches!(self.hints(dt), Hints::Regular(_));
        if self.is_app(t) && self.is_app(s) && dt == ds && regular && !self.pair_seen(false, t, s) {
            let tf = expr::app_fn(&self.st, t);
            let sf = expr::app_fn(&self.st, s);
            let tl = self.const_levels(tf);
            let sl = self.const_levels(sf);
            // G8: if a pair of arguments is certainly not equal, `is_def_eq_args` cannot succeed, so the unfold comes first.
            let ne = self.certain_ne_args(t, s, 0, NE_DEPTH, false);
            if !ne && self.is_def_eq_levels(tl, sl) && self.is_def_eq_args(t, s) {
                return (Status::Equal, t, s);
            }
            self.pair_put(false, t, s);
        }
        let t1 = self.delta_step(t);
        let s1 = self.delta_step(s);
        (Status::Continue, t1, s1)
    }

    /// `lazy_delta_reduction_step`. It returns the status and the new terms.
    fn lazy_delta_reduction_step(&mut self, t0: ExprId, s0: ExprId) -> (Status, ExprId, ExprId) {
        let dt = self.is_delta(t0);
        let ds = self.is_delta(s0);
        let (st, t, s) = if dt == 0 && ds == 0 {
            (Status::Unknown, t0, s0)
        } else if dt != 0 && ds == 0 {
            match self.try_unfold_proj_app(s0) {
                Some(s1) => (Status::Continue, t0, s1),
                None => (Status::Continue, self.delta_step(t0), s0),
            }
        } else if dt == 0 {
            match self.try_unfold_proj_app(t0) {
                Some(t1) => (Status::Continue, t1, s0),
                None => (Status::Continue, t0, self.delta_step(s0)),
            }
        } else {
            self.lazy_delta_both(t0, s0, dt, ds)
        };
        if st != Status::Continue || self.bad() {
            return (st, t, s);
        }
        match self.quick_is_def_eq(t, s) {
            LBool::True => (Status::Equal, t, s),
            LBool::False => (Status::Diff, t, s),
            LBool::Undef => (Status::Continue, t, s),
        }
    }

    /// `is_nat_zero`.
    fn is_nat_zero(&self, t: ExprId) -> bool {
        if t == self.b.e_nat_zero {
            return true;
        }
        match self.st.node(t) {
            Expr::Lit(Literal::Nat(n)) => self.st.nat(n).is_zero(),
            _ => false,
        }
    }

    /// `is_nat_succ`: the predecessor of a non-zero literal or of `Nat.succ x`.
    fn is_nat_succ(&mut self, t: ExprId) -> Option<ExprId> {
        if let Expr::Lit(Literal::Nat(n)) = self.st.node(t) {
            let v = self.st.nat(n).clone();
            if !v.is_zero() {
                let p = v.sub(&rulean_nat::Nat::from_u64(1));
                let id = self.st.intern_nat(p);
                return Some(self.st.mk_nat_lit(id));
            }
        }
        let f = expr::app_fn(&self.st, t);
        if f == self.b.e_nat_succ && expr::app_num_args(&self.st, t) == 1 {
            return Some(self.app_arg(t));
        }
        None
    }

    /// `is_def_eq_offset`.
    fn is_def_eq_offset(&mut self, t: ExprId, s: ExprId) -> LBool {
        if !self.pin_on(PIN_NAT) {
            return LBool::Undef;
        }
        if self.is_nat_zero(t) && self.is_nat_zero(s) {
            return LBool::True;
        }
        let pt = self.is_nat_succ(t);
        let ps = self.is_nat_succ(s);
        match (pt, ps) {
            (Some(a), Some(b)) => to_lbool(self.is_def_eq_core(a, b)),
            _ => LBool::Undef,
        }
    }

    /// One round of `lazy_delta_reduction` before the delta step: the offsets and the `Nat` extension. `Undef` means that the loop goes on.
    fn lazy_delta_nat(&mut self, t: ExprId, s: ExprId) -> LBool {
        let r = self.is_def_eq_offset(t, s);
        if r != LBool::Undef {
            return r;
        }
        let no_fvar = !expr::has_fvar(&self.st, t) && !expr::has_fvar(&self.st, s);
        if no_fvar || self.eager {
            if let Some(tv) = self.reduce_nat(t) {
                return to_lbool(self.is_def_eq_core(tv, s));
            }
            if self.bad() {
                return LBool::False;
            }
            if let Some(sv) = self.reduce_nat(s) {
                return to_lbool(self.is_def_eq_core(t, sv));
            }
        }
        LBool::Undef
    }

    /// `lazy_delta_reduction`. It returns the result and the last terms, because the caller uses them when the result is `Undef`.
    fn lazy_delta_reduction(&mut self, t0: ExprId, s0: ExprId) -> (LBool, ExprId, ExprId) {
        let mut t = t0;
        let mut s = s0;
        let mut r = LBool::Undef;
        let mut done = false;
        let mut steps: u32 = 0;
        while !done && !self.bad() {
            steps += 1;
            let n = self.lazy_delta_nat(t, s);
            // Engine G: after `G_CMP_AFTER` steps with no result, two closed terms that compute to different data are not equal (spec perf/10). The step does not come first, because engine R shows most equal pairs in a few steps, and engine G computes the full values.
            let g = if steps == G_CMP_AFTER && n == LBool::Undef {
                self.ground_cmp(t, s)
            } else {
                0
            };
            if g == 4 {
                self.gcmp_block += 1;
            }
            if n != LBool::Undef {
                r = n;
                done = true;
            } else if g == 1 {
                r = LBool::False;
                done = true;
            } else {
                let (st, t1, s1) = self.lazy_delta_reduction_step(t, s);
                t = t1;
                s = s1;
                match st {
                    Status::Continue => {}
                    Status::Unknown => done = true,
                    Status::Equal => {
                        r = LBool::True;
                        done = true;
                    }
                    Status::Diff => {
                        r = LBool::False;
                        done = true;
                    }
                }
            }
        }
        if self.bad() {
            return (LBool::False, t, s);
        }
        (r, t, s)
    }

    /// `lazy_delta_proj_reduction`: `t.i =?= s.i` by lazy unfolding of `t` and `s`.
    fn lazy_delta_proj_reduction(
        &mut self,
        t0: ExprId,
        s0: ExprId,
        sname: NameId,
        idx: u32,
    ) -> bool {
        let mut t = t0;
        let mut s = s0;
        let mut equal = false;
        let mut done = false;
        while !done && !self.bad() {
            let (r, t1, s1) = self.lazy_delta_reduction_step(t, s);
            t = t1;
            s = s1;
            match r {
                Status::Continue => {}
                Status::Equal => {
                    equal = true;
                    done = true;
                }
                Status::Unknown | Status::Diff => done = true,
            }
        }
        if self.bad() {
            return false;
        }
        if equal {
            return true;
        }
        let tp = self.reduce_proj_core(t, sname, idx);
        let sp = match tp {
            Some(_) => self.reduce_proj_core(s, sname, idx),
            None => None,
        };
        match (tp, sp) {
            (Some(a), Some(b)) => self.is_def_eq_core(a, b),
            _ => self.is_def_eq_core(t, s),
        }
    }

    // The other extensions.

    /// `try_string_lit_expansion_core`.
    fn try_string_lit_expansion_core(&mut self, t: ExprId, s: ExprId) -> LBool {
        let lit = match self.string_lit(t) {
            Some(x) => x,
            None => return LBool::Undef,
        };
        if !self.is_app(s) || self.app_fn1(s) != self.b.e_string_of_list {
            return LBool::Undef;
        }
        let c = self.string_lit_to_constructor(lit);
        let w = self.whnf(c);
        to_lbool(self.is_def_eq_core(w, s))
    }

    fn try_string_lit_expansion(&mut self, t: ExprId, s: ExprId) -> LBool {
        if !self.pin_on(PIN_STRING) {
            return LBool::Undef;
        }
        let r = self.try_string_lit_expansion_core(t, s);
        if r != LBool::Undef {
            return r;
        }
        self.try_string_lit_expansion_core(s, t)
    }

    /// `is_def_eq_unit_like`: two terms of a structure with one constructor and no fields.
    pub(crate) fn is_def_eq_unit_like(&mut self, t: ExprId, s: ExprId) -> bool {
        let ty = self.infer(t);
        let t_type = self.whnf(ty);
        if self.bad() {
            return false;
        }
        let i = expr::app_fn(&self.st, t_type);
        let n = match self.st.node(i) {
            Expr::Const(n, _) => n,
            _ => return false,
        };
        if !self.is_non_rec_structure(n, t) {
            return false;
        }
        let c = match self.first_ctor(n, t) {
            Some(c) => c,
            None => return false,
        };
        let cs = self.get_const(c, t);
        if cs == 0 {
            return false;
        }
        let nfields = match &self.env.at(cs).kind {
            ConstKind::Ctor(k) => k.nfields,
            _ => return false,
        };
        if nfields != 0 {
            return false;
        }
        let s_type = self.infer(s);
        if self.bad() {
            return false;
        }
        self.is_def_eq_core(t_type, s_type)
    }

    // The main function.

    /// `is_def_eq_core` with the depth guard.
    pub(crate) fn is_def_eq_core(&mut self, t: ExprId, s: ExprId) -> bool {
        if self.bad() {
            return false;
        }
        if !self.enter_beat(t) {
            return false;
        }
        let r = self.is_def_eq_core_body(t, s);
        self.leave_beat();
        r && !self.bad()
    }

    /// The steps of `is_def_eq_core` up to lazy delta reduction.
    fn is_def_eq_core_body(&mut self, t: ExprId, s: ExprId) -> bool {
        let r = self.quick_is_def_eq(t, s);
        if r != LBool::Undef {
            return r == LBool::True;
        }
        // Engine G: a closed term against a scalar is computed to its value in one pass (spec perf/10).
        if let Some(r) = self.ground_defeq(t, s) {
            return r;
        }
        // Proofs by reflection: `t =?= Bool.true` with `t` closed.
        if (!expr::has_fvar(&self.st, t) || self.eager)
            && self.is_constant_named(s, self.b.bool_true)
        {
            let w = self.whnf(t);
            if self.is_constant_named(w, self.b.bool_true) {
                return true;
            }
        }
        // With `proof_irrel_first` (lean4#15103), proof irrelevance comes before `whnf_core`, so a proof is not reduced.
        if self.flags.proof_irrel_first {
            let r = self.proof_irrel_step(t, s);
            if r != LBool::Undef {
                return r == LBool::True;
            }
        }
        let t_n = self.whnf_core(t, false, true);
        let s_n = self.whnf_core(s, false, true);
        if self.bad() {
            return false;
        }
        if t_n != t || s_n != s {
            let r = self.quick_is_def_eq(t_n, s_n);
            if r != LBool::Undef {
                return r == LBool::True;
            }
        }
        if !self.flags.proof_irrel_first {
            let r = self.proof_irrel_step(t_n, s_n);
            if r != LBool::Undef {
                return r == LBool::True;
            }
        }
        // `lazy_delta_reduction` can block `ground_cmp` for the sub-queries of this query.
        let block = self.gcmp_block;
        let (r, t_n, s_n) = self.lazy_delta_reduction(t_n, s_n);
        let out = if r != LBool::Undef {
            r == LBool::True
        } else {
            self.is_def_eq_whnf(t_n, s_n)
        };
        self.gcmp_block = block;
        out
    }

    /// The steps of `is_def_eq_core` after lazy delta reduction.
    fn is_def_eq_whnf(&mut self, t_n: ExprId, s_n: ExprId) -> bool {
        match (self.st.node(t_n), self.st.node(s_n)) {
            (Expr::Const(a, la), Expr::Const(b, lb)) => {
                if a == b && self.is_def_eq_levels(la, lb) {
                    return true;
                }
            }
            (Expr::FVar(a, _), Expr::FVar(b, _)) => {
                if a == b {
                    return true;
                }
            }
            (Expr::Proj(a), Expr::Proj(b)) => {
                if a.struct_name == b.struct_name
                    && a.index == b.index
                    && self.lazy_delta_proj_reduction(a.expr, b.expr, a.struct_name, a.index)
                {
                    return true;
                }
            }
            _ => {}
        }
        if self.bad() {
            return false;
        }
        let t_nn = self.whnf_core(t_n, false, false);
        let s_nn = self.whnf_core(s_n, false, false);
        if self.bad() {
            return false;
        }
        if t_nn != t_n || s_nn != s_n {
            return self.is_def_eq_core(t_nn, s_nn);
        }
        let anon = self.st.anon();
        if self.is_def_eq_app(t_n, s_n) {
            return true;
        }
        if self.try_eta_expansion(t_n, s_n) {
            self.note(Rule::EtaFn, anon);
            return true;
        }
        if !self.same_full_ctor(t_n, s_n) && self.try_eta_struct(t_n, s_n) {
            self.note(Rule::EtaStruct, anon);
            return true;
        }
        let r = self.try_string_lit_expansion(t_n, s_n);
        if r != LBool::Undef {
            self.note(Rule::StringLit, anon);
            return r == LBool::True;
        }
        let u = self.is_def_eq_unit_like(t_n, s_n);
        if u {
            self.note(Rule::UnitLike, anon);
        }
        u
    }

    // Certain refutations (spec perf/10, G8).

    /// The head of a term in weak head normal form, for `certain_ne`. `HK_NONE` is a term that can still reduce or that a rule other than `is_def_eq_app` can make equal to another term.
    fn head_kind(&mut self, e: ExprId) -> u32 {
        if let Expr::Lit(Literal::Nat(_)) = self.st.node(e) {
            return HK_LIT;
        }
        let f = expr::app_fn(&self.st, e);
        match self.st.node(f) {
            Expr::FVar(_, _) => {
                if self.is_let_fvar(f) {
                    HK_NONE
                } else {
                    HK_FVAR
                }
            }
            Expr::Const(n, _) => {
                if self.ctor_shape(n).is_some() {
                    HK_CTOR
                } else if self.stuck_rec_major(e).is_some() {
                    HK_REC
                } else {
                    HK_NONE
                }
            }
            Expr::Proj(p) => {
                let v = self.whnf(p.expr);
                let k = self.head_kind(v);
                if k == HK_FVAR || k == HK_REC || k == HK_PROJ {
                    HK_PROJ
                } else {
                    HK_NONE
                }
            }
            _ => HK_NONE,
        }
    }

    /// The major premise of `e` if `e` is an application of a recursor that is not K-like, the type of the major premise has two or more constructors, and the major premise in weak head normal form has a rigid head.
    fn stuck_rec_major(&mut self, e: ExprId) -> Option<ExprId> {
        let n = self.const_name(expr::app_fn(&self.st, e));
        let slot = self.find_const(n);
        let r = if slot == 0 {
            None
        } else {
            self.rec_shape(slot)
        };
        let (k, idx) = match r {
            Some(r) => (r.k, r.major_idx as usize),
            None => (true, 0),
        };
        if k {
            return None;
        }
        // The major premise is read in place, so the check makes no vector of the arguments (spec perf/04.3 A9).
        let major = match expr::app_arg(&self.st, e, idx) {
            Some(a) => a,
            None => return None,
        };
        let mi = self.major_induct(slot, idx as u32);
        if !self.many_ctors(mi) {
            return None;
        }
        let m = self.whnf(major);
        let hk = self.head_kind(m);
        if hk == HK_FVAR || hk == HK_REC || hk == HK_PROJ {
            Some(m)
        } else {
            None
        }
    }

    /// True if `n` is an inductive type with two or more constructors. Such a type has no structure eta and is not unit-like.
    fn many_ctors(&mut self, n: NameId) -> bool {
        let s = self.find_const(n);
        if s == 0 {
            return false;
        }
        match &self.env.at(s).kind {
            ConstKind::Induct(i) => i.ctors.len() >= 2,
            _ => false,
        }
    }

    /// True if the type of `e` is an inductive type with two or more constructors in a sort that is not zero for all values of the level parameters. So proof irrelevance, structure eta and the unit-like rule do not apply to `e`.
    fn is_data_value(&mut self, e: ExprId) -> bool {
        let ty = self.infer(e);
        let w = self.whnf(ty);
        let wn = self.const_name(expr::app_fn(&self.st, w));
        if self.bad() || !self.many_ctors(wn) {
            return false;
        }
        let tt = self.infer(w);
        let s = self.whnf(tt);
        if self.bad() {
            return false;
        }
        match self.st.node(s) {
            Expr::Sort(l) => level::is_not_zero(&self.st, l),
            _ => false,
        }
    }

    /// True if some pair of arguments of `a` and `b` from index `from` is certainly not equal. The two terms have the same number of arguments.
    fn certain_ne_args(
        &mut self,
        a: ExprId,
        b: ExprId,
        from: usize,
        depth: u32,
        full: bool,
    ) -> bool {
        let mut xs = self.take_vec();
        let mut ys = self.take_vec();
        expr::app_args(&self.st, a, &mut xs);
        expr::app_args(&self.st, b, &mut ys);
        let mut ne = false;
        let mut i = from;
        while !ne && xs.len() == ys.len() && i < xs.len() {
            ne = self.certain_ne(xs[i], ys[i], depth, full);
            i += 1;
        }
        self.give_vec(xs);
        self.give_vec(ys);
        ne
    }

    /// The structure step of `certain_ne`, for two terms in weak head normal form with the head kinds `ka` and `kb`.
    fn certain_ne_shape(&mut self, a: ExprId, b: ExprId, ka: u32, kb: u32, depth: u32) -> bool {
        let fa = expr::app_fn(&self.st, a);
        let fb = expr::app_fn(&self.st, b);
        let rigid_a = ka == HK_FVAR || ka == HK_REC || ka == HK_PROJ;
        let rigid_b = kb == HK_FVAR || kb == HK_REC || kb == HK_PROJ;
        if ka != kb {
            // A literal against a constructor needs the literal as a constructor, so this step does not decide it.
            rigid_a || rigid_b
        } else if ka == HK_LIT {
            match (self.st.node(a), self.st.node(b)) {
                (Expr::Lit(x), Expr::Lit(y)) => !self.lit_eq(x, y),
                _ => false,
            }
        } else if ka == HK_CTOR || ka == HK_FVAR {
            if fa != fb {
                true
            } else {
                // The arguments are searched only at a data type, because a search at a structure cannot give a refutation.
                let (from, data) = match self.st.node(fa) {
                    Expr::Const(n, _) => match self.ctor_shape(n) {
                        Some((i, p, _)) => (p as usize, self.many_ctors(i)),
                        None => (0, false),
                    },
                    _ => (0, self.is_data_value(a)),
                };
                data && self.certain_ne_args(a, b, from, depth - 1, true)
            }
        } else if ka == HK_REC {
            if self.const_name(fa) != self.const_name(fb) {
                true
            } else {
                let ma = self.stuck_rec_major(a);
                let mb = self.stuck_rec_major(b);
                match (ma, mb) {
                    (Some(x), Some(y)) => self.certain_ne(x, y, depth - 1, true),
                    _ => false,
                }
            }
        } else {
            false
        }
    }

    /// `certain_ne`: true only if the official kernel returns false for `a =?= b`. Both terms in weak head normal form have rigid heads or are constructors or literals, the heads or some arguments at a data type are certainly not equal, and the type of `a` is a data type. Then no step of `is_def_eq_core` makes the terms equal: lazy delta reduction cannot unfold them, `is_def_eq_app` finds a pair that is not equal, and eta, structure eta, proof irrelevance and the unit-like rule do not apply. This is the argument of `ground_cmp` (G4) for open terms. The result does not use engine F.
    ///
    /// With `full` false, the terms go through `whnf_core` and not `whnf`, so a term with a definition at its head is not unfolded. Lazy delta reduction uses this form, because there an unfold of an argument can cost more than the query.
    pub(crate) fn certain_ne(&mut self, a0: ExprId, b0: ExprId, depth: u32, full: bool) -> bool {
        if depth == 0 || a0 == b0 {
            return false;
        }
        let (a, b) = if full {
            (self.whnf(a0), self.whnf(b0))
        } else {
            (
                self.whnf_core(a0, false, false),
                self.whnf_core(b0, false, false),
            )
        };
        if self.bad() || a == b {
            return false;
        }
        let ka = self.head_kind(a);
        let kb = self.head_kind(b);
        if ka == HK_NONE || kb == HK_NONE || self.bad() {
            return false;
        }
        self.certain_ne_shape(a, b, ka, kb, depth) && !self.bad() && self.is_data_value(a)
    }

    /// `is_def_eq`: definitional equality. With `Engine::F`, engine F tries the query first (spec 05.1). A true result goes into the success cache.
    pub fn is_def_eq(&mut self, t: ExprId, s: ExprId) -> bool {
        // Engine F does not read the success caches, so a known success is found here first. Engine R finds it in `quick_is_def_eq`. On Init, 7.7 M of the 8.9 M queries at this point have the same handle on the two sides, so the same handle comes first and the two lookups do not run for it (spec perf/11.25).
        if self.engine == Engine::F && self.eq_depth == 0 {
            if t == s {
                return true;
            }
            if self.pair_seen(true, t, s) || self.sess_seen(t, s) {
                return true;
            }
        }
        // Only a mark of this call counts.
        self.known_pair = (self.dummy, self.dummy);
        let r = self.is_def_eq_shared(t, s);
        // The quick check finds this pair again with no work, so it is not put in the caches.
        if r && self.known_pair != (t, s) {
            self.pair_put(true, t, s);
        }
        r
    }
}
