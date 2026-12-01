//! Type inference of engine V (spec perf/19.6).
//!
//! `v_infer(term, env, sub, depth, check)` gives the type of a stored term as a value. The environment holds the values of the bound variables. Under a binder of the term, the variable is the canonical local of (depth, domain), so the type of an entry is in its head. `depth` is more than the depth of each local in `env`, so a new local is not equal to a local of `env`.
//!
//! The check mode (`check` true) checks each part of the term, as `infer_type_core` of engine R does with `infer_only` false. The infer mode only computes the type. Both modes use the infer memo at (term, env, sub). A result of the check mode is also a result of the infer mode. A result of the check mode depends on the safety and the level parameters of the declaration, so its entry has the check key of the declaration (`v_check_key`).
//!
//! The type of a lambda is a pi type with a typed closure: the application of the closure to a value `w` is the type of the body with `w` for the variable, in the infer mode. So the inference of a lambda makes no term and no read-back.
//!
//! Each case that engine V does not handle makes engine V stop, and engine R then checks the declaration.

use rulean_format::Safety;
use rulean_store::ids::low;
use rulean_store::{Base, Expr, ExprId, Flags, LevelId, LevelListId, Literal, NameId};

use crate::env::ConstKind;
use crate::level;
use crate::source::Source;
use crate::tc::Checker;
use crate::veval::{InferEntry, eval_slot, proj_slot};
use crate::vvalue::{Slot, VClo, VEnv, VHead, VId, VNode, VSpine, VSub};

impl<S: Source<B>, B: Base> Checker<S, B> {
    /// The canonical local of depth `d` with the type `ty`. The type is forced first, so the same type gives the same local.
    pub(crate) fn v_local(&mut self, d: u32, ty: VId) -> VId {
        let t = self.v_force(ty);
        if self.vs.bad {
            return VId::NONE;
        }
        self.vs.a.local(d, t)
    }

    /// The check key of the term `e` in the current declaration: 1 plus the code of the safety, plus 3 times the key of the level parameters if `e` has a level parameter.
    fn v_check_key(&self, e: ExprId) -> u32 {
        let s = match self.safety {
            Safety::Safe => 1,
            Safety::Unsafe => 2,
            Safety::Partial => 3,
        };
        if self.st.flags(e).has(Flags::HAS_LEVEL_PARAM) {
            s + 3 * low(self.lp_key)
        } else {
            s
        }
    }

    /// The body of the closure `clo` with `a` for its variable, at depth `d`. A typed closure gives the type of its body, in the infer mode.
    pub(crate) fn v_inst_any(&mut self, clo: VClo, a: VId, d: u32) -> VId {
        if !clo.typed {
            return self.v_inst(clo, a);
        }
        let env = if self.st.loose_range(clo.body) == 0 {
            VEnv::NIL
        } else {
            self.vs.a.push_env(clo.env, a)
        };
        self.v_infer(clo.body, env, clo.sub, d, false)
    }

    /// The level of the sort `t` after `v_whnf`, or `None` with engine V stopped.
    pub(crate) fn v_sort_level(&mut self, t: VId) -> Option<LevelId> {
        let w = self.v_whnf(t);
        if self.vs.bad {
            return None;
        }
        match self.vs.a.node(w) {
            VNode::Sort(l) => Some(l),
            _ => {
                self.v_stop();
                None
            }
        }
    }

    /// The domain and the closure of the pi type `t` after `v_whnf`, or `None` with engine V stopped.
    pub(crate) fn v_pi(&mut self, t: VId) -> Option<(VId, VClo)> {
        let w = self.v_whnf(t);
        if self.vs.bad {
            return None;
        }
        match self.vs.a.node(w) {
            VNode::Pi(dom, clo) => Some((dom, clo)),
            _ => {
                self.v_stop();
                None
            }
        }
    }

    /// The type of the constant `c` with the levels `ls`, or `VId::NONE` with engine V stopped.
    pub(crate) fn v_const_type(&mut self, c: NameId, ls: LevelListId) -> VId {
        let s = self.env.find(c);
        if s == 0 {
            return self.v_stop();
        }
        let info = self.env.at(s);
        let ty = info.ty;
        let np = info.lparams.len();
        if self.st.level_list_items(ls).len() != np {
            return self.v_stop();
        }
        let sub = self.v_sub_of(c, ls, np);
        self.v_eval(ty, VEnv::NIL, sub)
    }

    /// `infer(e, env, sub)` at depth `d` (spec perf/19.6).
    pub fn v_infer(&mut self, e: ExprId, env: VEnv, sub: VSub, d: u32, check: bool) -> VId {
        if self.vs.bad {
            return VId::NONE;
        }
        if let Expr::BVar(i) = self.st.node(e) {
            return self.v_infer_bvar(env, i, d);
        }
        if self.vs.depth >= crate::veval::V_MAX_DEPTH {
            return self.v_stop();
        }
        let range = self.st.loose_range(e);
        let env = if range == 0 { VEnv::NIL } else { env };
        let ck = if check { self.v_check_key(e) } else { 0 };
        let slot = eval_slot(e, env, sub, self.vs.eval_bits);
        let x = self.vs.infers[slot];
        if x.v != u32::MAX && x.t == e.0 && x.e == env.0 && x.s == sub.0 && (!check || x.c == ck) {
            self.vs.stats.infer_hits += 1;
            return VId(x.v);
        }
        let ps = proj_slot(e, sub, self.vs.eval_bits);
        let p = self.vs.iprojs[ps];
        if range != 0
            && p.v != u32::MAX
            && p.t == e.0
            && p.s == sub.0
            && (!check || p.c == ck)
            && self.v_agree(VEnv(p.e), env, e, range)
        {
            self.vs.stats.infer_hits += 1;
            self.vs.infers[slot] = InferEntry {
                t: e.0,
                e: env.0,
                s: sub.0,
                v: p.v,
                c: p.c,
            };
            return VId(p.v);
        }
        self.vs.stats.infers += 1;
        self.vs.depth += 1;
        let r = self.v_infer_node(e, env, sub, d, check);
        self.vs.depth -= 1;
        if !self.vs.bad {
            // A result of the infer mode does not take the place of a result of the check mode for the same key.
            let y = self.vs.infers[slot];
            let same = y.v != u32::MAX && y.t == e.0 && y.e == env.0 && y.s == sub.0;
            if check || !same {
                self.vs.eval_fills += 1;
                let n = InferEntry {
                    t: e.0,
                    e: env.0,
                    s: sub.0,
                    v: r.0,
                    c: ck,
                };
                self.vs.infers[slot] = n;
                let q = self.vs.iprojs[ps];
                let qsame = q.v != u32::MAX && q.t == e.0 && q.s == sub.0;
                if range != 0 && (check || !qsame || q.c == 0) {
                    self.vs.iprojs[ps] = n;
                }
            }
        }
        r
    }

    /// The type of bound variable `i`.
    fn v_infer_bvar(&mut self, env: VEnv, i: u32, d: u32) -> VId {
        let v = self.vs.a.env_get(env, i);
        if v == VId::NONE {
            return self.v_stop();
        }
        match self.vs.a.node(v) {
            VNode::Neu(VHead::Local(_, ty, _), sp) => {
                if sp == VSpine::NIL {
                    ty
                } else {
                    self.v_type(v, d)
                }
            }
            VNode::Hole => self.v_stop(),
            _ => self.v_type(v, d),
        }
    }

    fn v_infer_node(&mut self, e: ExprId, env: VEnv, sub: VSub, d: u32, check: bool) -> VId {
        match self.st.node(e) {
            Expr::BVar(i) => self.v_infer_bvar(env, i, d),
            Expr::Sort(l) => {
                if check && self.v_level_undef(l) {
                    return self.v_stop();
                }
                let l = self.v_level(l, sub);
                let l1 = self.st.level_succ(l);
                self.vs.a.mk(VNode::Sort(l1))
            }
            Expr::Const(c, ls) => self.v_infer_const(c, ls, sub, check),
            Expr::App(..) => self.v_infer_app(e, env, sub, d, check),
            Expr::Lam(b) => {
                if check {
                    let s = self.v_infer(b.dom, env, sub, d, true);
                    if self.v_sort_level(s).is_none() {
                        return VId::NONE;
                    }
                }
                let dom = self.v_eval_arg(b.dom, env, sub);
                if check {
                    let x = self.v_local(d, dom);
                    let env2 = self.vs.a.push_env(env, x);
                    let tb = self.v_infer(b.body, env2, sub, d + 1, true);
                    // A type of the body with no local cannot have the variable of the lambda, so the pi type does not depend on it. Its codomain is then `tb` for each argument, and an application of the type does not infer the body again (spec perf/19.6).
                    if !self.vs.bad && tb != VId::NONE && !self.vs.a.is_open(tb) {
                        let cenv = self.vs.a.push_env(VEnv::NIL, tb);
                        let one = self.b.e_bvar1;
                        let clo = self.v_closure(one, cenv, VSub::ID);
                        return self.vs.a.mk(VNode::Pi(dom, clo));
                    }
                }
                let mut clo = self.v_closure(b.body, env, sub);
                clo.typed = true;
                if self.vs.bad {
                    return VId::NONE;
                }
                self.vs.a.mk(VNode::Pi(dom, clo))
            }
            Expr::Pi(b) => {
                let s1 = self.v_infer(b.dom, env, sub, d, check);
                let l1 = match self.v_sort_level(s1) {
                    Some(l) => l,
                    None => return VId::NONE,
                };
                let dom = self.v_eval_arg(b.dom, env, sub);
                let x = self.v_local(d, dom);
                let env2 = self.vs.a.push_env(env, x);
                let s2 = self.v_infer(b.body, env2, sub, d + 1, check);
                let l2 = match self.v_sort_level(s2) {
                    Some(l) => l,
                    None => return VId::NONE,
                };
                let l = level::mk_imax(&mut self.st, l1, l2);
                self.vs.a.mk(VNode::Sort(l))
            }
            Expr::Let(l) => {
                if check {
                    let s = self.v_infer(l.ty, env, sub, d, true);
                    if self.v_sort_level(s).is_none() {
                        return VId::NONE;
                    }
                }
                let ty = self.v_eval(l.ty, env, sub);
                if check {
                    let tv = self.v_infer(l.value, env, sub, d, true);
                    if !self.v_eq(tv, ty, d) {
                        return self.v_stop();
                    }
                }
                let val = self.v_eval_arg(l.value, env, sub);
                let tyf = self.v_force(ty);
                if self.vs.bad {
                    return VId::NONE;
                }
                let x = self.vs.a.let_local(d, tyf, val);
                let env2 = self.vs.a.push_env(env, x);
                self.v_infer(l.body, env2, sub, d + 1, check)
            }
            Expr::Lit(l) => self.v_infer_lit(l, check),
            Expr::Proj(p) => {
                let te = self.v_infer(p.expr, env, sub, d, check);
                let ev = self.v_eval(p.expr, env, sub);
                self.v_proj_type(p.struct_name, p.index, ev, te, d)
            }
            Expr::FVar(..) => self.v_stop(),
        }
    }

    /// True if the level `l` has a level parameter that the declaration does not have, when the checker checks the level parameters.
    fn v_level_undef(&self, l: LevelId) -> bool {
        self.check_lparams && level::undef_param(&self.st, l, &self.lparams) != 0
    }

    fn v_infer_const(&mut self, c: NameId, ls: LevelListId, sub: VSub, check: bool) -> VId {
        let s = self.env.find(c);
        if s == 0 {
            return self.v_stop();
        }
        if check {
            let info = self.env.at(s);
            let unsafe_use = info.is_unsafe() && self.safety != Safety::Unsafe;
            let partial_use = info.is_partial_defn() && self.safety == Safety::Safe;
            if unsafe_use || partial_use {
                return self.v_stop();
            }
            let n = self.st.level_list_items(ls).len();
            let mut i = 0;
            let mut undef = false;
            while i < n {
                let l = self.st.level_list_items(ls)[i];
                undef = undef || self.v_level_undef(l);
                i += 1;
            }
            if undef {
                return self.v_stop();
            }
        }
        let ls = self.v_levels(ls, sub);
        self.v_const_type(c, ls)
    }

    fn v_infer_lit(&mut self, l: Literal, check: bool) -> VId {
        match l {
            Literal::Nat(n) => {
                if check && Self::nat_size(self.st.nat(n)) > self.nat_max {
                    return self.v_stop();
                }
                let t = self.b.e_nat;
                self.v_eval(t, VEnv::NIL, VSub::ID)
            }
            Literal::Str(_) => {
                let t = self.b.e_string;
                self.v_eval(t, VEnv::NIL, VSub::ID)
            }
        }
    }

    /// The type of the application `e`: the type of the head, and for each argument a step of a pi type. The check mode tests that the type of each argument is equal to the domain.
    fn v_infer_app(&mut self, e: ExprId, env: VEnv, sub: VSub, d: u32, check: bool) -> VId {
        let mut args = self.take_vec();
        let f = crate::expr::app_args(&self.st, e, &mut args);
        let t = self.v_infer(f, env, sub, d, check);
        let r = self.v_pi_terms(t, &args, env, sub, d, check);
        self.give_vec(args);
        r
    }

    /// The pi type `t` applied to the values of the terms `args` in `env`. A pi type whose codomain is a pi term does not become a value at each argument: the cursor (term, environment, values that wait) follows the pi terms, and only the domains that the check mode compares are evaluated (spec perf/19.6).
    fn v_pi_terms(
        &mut self,
        t: VId,
        args: &[ExprId],
        env: VEnv,
        sub: VSub,
        d: u32,
        check: bool,
    ) -> VId {
        let b = self.vs.stk.len();
        let mut cur = PiCursor::NONE;
        let mut t = t;
        let mut i = 0;
        while i < args.len() && !self.vs.bad {
            let a = args[i];
            let step = self.v_pi_step(&mut cur, t, b, check);
            if let Some((dom, reads)) = step {
                if check && !self.v_check_arg(a, env, sub, d, dom) {
                    self.v_stop();
                }
                let av = if reads {
                    self.v_eval(a, env, sub)
                } else {
                    self.vs.stats.skipped_args += 1;
                    self.vs.a.hole()
                };
                if !self.vs.bad {
                    t = self.v_pi_push(&mut cur, t, av, b, d);
                }
            }
            i += 1;
        }
        let r = self.v_pi_end(cur, t, b);
        self.vs.stk.truncate(b);
        r
    }

    /// True if the term `a` in `env` has the type `ty` at depth `d`. A lambda against a pi type checks its domain against the domain of the pi type and its body against the codomain, so engine V does not make the pi type of the lambda (spec perf/19.22). Another term compares its type with `ty`.
    fn v_check_arg(&mut self, a: ExprId, env: VEnv, sub: VSub, d: u32, ty: VId) -> bool {
        if let Expr::Lam(b) = self.st.node(a) {
            let t = self.v_whnf_core(ty);
            if let VNode::Pi(pd, pc) = self.vs.a.node(t) {
                if self.vs.depth >= crate::veval::V_MAX_DEPTH {
                    self.v_stop();
                    return false;
                }
                self.vs.depth += 1;
                let ok = self.v_check_lam(b.dom, b.body, env, sub, d, pd, pc);
                self.vs.depth -= 1;
                return ok;
            }
        }
        let ta = self.v_infer(a, env, sub, d, true);
        self.v_eq(ta, ty, d)
    }

    /// True if the lambda with the domain `dom` and the body `body` in `env` has the pi type with the domain `pd` and the codomain `pc`.
    #[allow(clippy::too_many_arguments)]
    fn v_check_lam(
        &mut self,
        dom: ExprId,
        body: ExprId,
        env: VEnv,
        sub: VSub,
        d: u32,
        pd: VId,
        pc: VClo,
    ) -> bool {
        let s = self.v_infer(dom, env, sub, d, true);
        if self.v_sort_level(s).is_none() {
            return false;
        }
        let dv = self.v_eval_arg(dom, env, sub);
        if !self.v_eq(dv, pd, d) {
            return false;
        }
        let x = self.v_local(d, dv);
        let env2 = self.vs.a.push_env(env, x);
        let cod = self.v_inst_any(pc, x, d + 1);
        if self.vs.bad {
            return false;
        }
        self.v_check_arg(body, env2, sub, d + 1, cod)
    }

    /// The pi type `t` applied to the values `stk[lo..hi]`, as `v_pi_terms` in the infer mode.
    fn v_pi_vals(&mut self, t: VId, lo: usize, hi: usize, d: u32) -> VId {
        let b = self.vs.stk.len();
        let mut cur = PiCursor::NONE;
        let mut t = t;
        let mut i = lo;
        while i < hi && !self.vs.bad {
            let step = self.v_pi_step(&mut cur, t, b, false);
            if step.is_some() {
                let av = self.vs.stk[i];
                t = self.v_pi_push(&mut cur, t, av, b, d);
            }
            i += 1;
        }
        let r = self.v_pi_end(cur, t, b);
        self.vs.stk.truncate(b);
        r
    }

    /// The domain of the next step of the pi type of the cursor `cur`, or of `t` if the cursor is off, and true if the codomain reads its variable. In the check mode the domain is a value. Else it is `VId::NONE`. `None` stops engine V.
    fn v_pi_step(
        &mut self,
        cur: &mut PiCursor,
        t: VId,
        b: usize,
        check: bool,
    ) -> Option<(VId, bool)> {
        if cur.on
            && let Expr::Pi(p) = self.st.node(cur.body)
        {
            let dom = if check {
                let e2 = self.vs.a.push_env_many(cur.env, &self.vs.stk[b..]);
                self.vs.stk.truncate(b);
                cur.env = e2;
                self.v_eval(p.dom, e2, cur.sub)
            } else {
                VId::NONE
            };
            cur.next = p.body;
            let reads = self.v_mask(p.body) & 1 != 0;
            return Some((dom, reads));
        }
        let tv = if cur.on {
            let v = self.v_cursor_value(*cur, b);
            cur.on = false;
            v
        } else {
            t
        };
        match self.v_pi(tv) {
            Some((dom, clo)) => {
                cur.clo = clo;
                cur.next = clo.body;
                cur.from_value = true;
                Some((dom, clo.reads))
            }
            None => None,
        }
    }

    /// The step of the cursor `cur` with the value `av` for the variable of the pi type of `v_pi_step`. It gives the type value if the cursor is off after the step.
    fn v_pi_push(&mut self, cur: &mut PiCursor, t: VId, av: VId, b: usize, d: u32) -> VId {
        if cur.from_value {
            cur.from_value = false;
            let clo = cur.clo;
            if clo.typed {
                cur.on = false;
                return self.v_inst_any(clo, av, d);
            }
            cur.on = true;
            cur.body = clo.body;
            cur.env = clo.env;
            cur.sub = clo.sub;
            self.vs.stk.truncate(b);
            self.vs.stk.push(av);
            return t;
        }
        cur.body = cur.next;
        self.vs.stk.push(av);
        t
    }

    /// The type value at the end: the value of the cursor, or `t` if the cursor is off.
    fn v_pi_end(&mut self, cur: PiCursor, t: VId, b: usize) -> VId {
        if self.vs.bad {
            return VId::NONE;
        }
        if cur.on {
            return self.v_cursor_value(cur, b);
        }
        t
    }

    /// The value of the body of the cursor `cur` in its environment with the values `stk[b..]` pushed on it. The values are removed from the stack.
    fn v_cursor_value(&mut self, cur: PiCursor, b: usize) -> VId {
        let env = if self.st.loose_range(cur.body) == 0 {
            VEnv::NIL
        } else {
            self.vs.a.push_env_many(cur.env, &self.vs.stk[b..])
        };
        self.vs.stk.truncate(b);
        self.v_eval(cur.body, env, cur.sub)
    }

    /// True if the type `t` is a proposition: the type of `t` is a sort whose level normalizes to zero. If the type of `t` is not a sort, engine V stops.
    pub(crate) fn v_is_prop(&mut self, t: VId, d: u32) -> bool {
        let tt = self.v_type(t, d);
        if self.vs.bad {
            return false;
        }
        let w = self.v_whnf(tt);
        if self.vs.bad {
            return false;
        }
        // As `is_prop` of engine R, a level that normalizes to zero is `Prop`. A test of the handle of zero lets the projection of a structure in `Sort (imax u 0)` escape the rule of `Prop`.
        match self.vs.a.node(w) {
            VNode::Sort(l) => level::normalizes_to_zero(&self.st, l),
            _ => {
                // Engine R gives `TypeExpected` here (`ensure_sort`), so engine V must not decide.
                self.v_stop();
                false
            }
        }
    }

    /// The type of the projection `i` of the structure `ev`, whose type is `te` (`infer_proj`).
    pub(crate) fn v_proj_type(&mut self, sname: NameId, i: u32, ev: VId, te: VId, d: u32) -> VId {
        if self.vs.bad {
            return VId::NONE;
        }
        let tw = self.v_whnf(te);
        if self.vs.bad {
            return VId::NONE;
        }
        let (iname, ls, sp) = match self.vs.a.node(tw) {
            VNode::Neu(VHead::Const(c, ls), sp) => (c, ls, sp),
            _ => return self.v_stop(),
        };
        if iname != sname {
            return self.v_stop();
        }
        let s = self.env.find(iname);
        if s == 0 {
            return self.v_stop();
        }
        let (np, ni, ctor) = match &self.env.at(s).kind {
            ConstKind::Induct(info) => {
                if info.ctors.len() == 1 {
                    (info.nparams, info.nindices, info.ctors[0])
                } else {
                    (0, 0, self.st.anon())
                }
            }
            _ => (0, 0, self.st.anon()),
        };
        if ctor == self.st.anon() || self.vs.a.spine_len(sp) != np + ni {
            return self.v_stop();
        }
        let is_prop = self.v_is_prop(tw, d);
        let b = self.vs.stk.len();
        self.vs.a.spine_push_args(sp, &mut self.vs.stk);
        let mut r = self.v_const_type(ctor, ls);
        let mut k = 0;
        while k < np && !self.vs.bad {
            match self.v_pi(r) {
                Some((_, clo)) => {
                    let a = self.vs.stk[b + k as usize];
                    r = self.v_inst_any(clo, a, d);
                }
                None => {
                    self.v_stop();
                }
            }
            k += 1;
        }
        self.vs.stk.truncate(b);
        let mut j = 0;
        while j < i && !self.vs.bad {
            match self.v_pi(r) {
                Some((dom, clo)) => {
                    let a = if clo.reads {
                        if is_prop && !self.v_is_prop(dom, d) {
                            self.v_stop();
                        }
                        self.v_proj(sname, j, ev)
                    } else {
                        self.vs.a.hole()
                    };
                    if !self.vs.bad {
                        r = self.v_inst_any(clo, a, d);
                    }
                }
                None => {
                    self.v_stop();
                }
            }
            j += 1;
        }
        let dom = match self.v_pi(r) {
            Some((dom, _)) => dom,
            None => return self.v_stop(),
        };
        if is_prop && !self.v_is_prop(dom, d) {
            return self.v_stop();
        }
        if self.vs.bad { VId::NONE } else { dom }
    }

    /// The type of the value `v` at depth `d`, with the memo slot of the value.
    pub fn v_type(&mut self, v: VId, d: u32) -> VId {
        let v = self.v_force(v);
        if self.vs.bad {
            return VId::NONE;
        }
        let m = self.vs.a.memo(v, Slot::Type);
        if m != VId::NONE {
            return m;
        }
        if self.vs.depth >= crate::veval::V_MAX_DEPTH {
            return self.v_stop();
        }
        self.vs.depth += 1;
        let r = self.v_type_node(v, d);
        self.vs.depth -= 1;
        if !self.vs.bad {
            self.vs.a.set_memo(v, Slot::Type, r);
        }
        r
    }

    fn v_type_node(&mut self, v: VId, d: u32) -> VId {
        match self.vs.a.node(v) {
            VNode::Sort(l) => {
                let l1 = self.st.level_succ(l);
                self.vs.a.mk(VNode::Sort(l1))
            }
            VNode::Lit(l) => self.v_infer_lit(l, false),
            VNode::Big(_) => {
                let t = self.b.e_nat;
                self.v_eval(t, VEnv::NIL, VSub::ID)
            }
            VNode::Lam(dom, clo) => {
                let mut c = clo;
                c.typed = true;
                self.vs.a.mk(VNode::Pi(dom, c))
            }
            VNode::Pi(dom, clo) => {
                let t1 = self.v_type(dom, d);
                let l1 = match self.v_sort_level(t1) {
                    Some(l) => l,
                    None => return VId::NONE,
                };
                let x = self.v_local(d, dom);
                let cod = self.v_inst_any(clo, x, d + 1);
                let t2 = self.v_type(cod, d + 1);
                let l2 = match self.v_sort_level(t2) {
                    Some(l) => l,
                    None => return VId::NONE,
                };
                let l = level::mk_imax(&mut self.st, l1, l2);
                self.vs.a.mk(VNode::Sort(l))
            }
            VNode::Neu(h, sp) => {
                let ht = match h {
                    VHead::Local(_, ty, _) => ty,
                    VHead::Const(c, ls) => self.v_const_type(c, ls),
                    VHead::Proj(s, i, w) => {
                        let tw = self.v_type(w, d);
                        self.v_proj_type(s, i, w, tw, d)
                    }
                };
                self.v_type_spine(ht, sp, d)
            }
            _ => self.v_stop(),
        }
    }

    /// The type `t` of a head, applied to the arguments of the spine `sp`.
    fn v_type_spine(&mut self, t: VId, sp: VSpine, d: u32) -> VId {
        if sp == VSpine::NIL {
            return t;
        }
        let b = self.vs.stk.len();
        let n = self.vs.a.spine_push_args(sp, &mut self.vs.stk);
        let r = self.v_pi_vals(t, b, b + n, d);
        self.vs.stk.truncate(b);
        r
    }
}

/// The state of `v_pi_terms` and `v_pi_vals`. When `on` is true, the type is the value of the pi term `body` in `env` with the values that wait on the stack pushed on it. `next` is the codomain of the step that `v_pi_step` found. If `from_value` is true, that step came from a pi value with the closure `clo`.
#[derive(Clone, Copy)]
struct PiCursor {
    on: bool,
    from_value: bool,
    body: ExprId,
    next: ExprId,
    env: VEnv,
    sub: VSub,
    clo: VClo,
}

impl PiCursor {
    const NONE: PiCursor = PiCursor {
        on: false,
        from_value: false,
        body: ExprId(0),
        next: ExprId(0),
        env: VEnv::NIL,
        sub: VSub::ID,
        clo: VClo {
            body: ExprId(0),
            env: VEnv::NIL,
            sub: VSub::ID,
            typed: false,
            reads: false,
        },
    };
}
