//! The compare of engine V with no eval (spec perf/19.21).
//!
//! `v_same_body` gives true if the bodies of two closures are the same term. Two values compare by their form: the same handle, or the same structure, where a suspension and a closure compare by their terms. Two terms compare in lock step. A bound variable of a term reads its environment, and a level of a term goes through its substitution. The compare does not eval, force or unfold, so it uses no work of engine V. A false result only means that the compare did not find the equality. The fuel `SAME_FUEL` limits the steps of one call.
//!
//! Two terms that are the same term after the substitution of their environments and their level substitutions have the same value, so a true result is a definitional equality by reflexivity. Two levels compare with `level::is_equivalent`.

use rulean_store::{Base, Expr, ExprId, Flags, LevelId};

use crate::level;
use crate::source::Source;
use crate::tc::Checker;
use crate::vvalue::{VEnv, VHead, VId, VNode, VSpine, VSub};

/// The largest number of steps of one `v_same` call.
const SAME_FUEL: u32 = 512;

impl<S: Source<B>, B: Base> Checker<S, B> {
    /// True if the bodies of two closures with the same binder are the same term. The caller tests that the two closures have the same `typed` flag.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn v_same_body(
        &mut self,
        e1: ExprId,
        n1: VEnv,
        s1: VSub,
        e2: ExprId,
        n2: VEnv,
        s2: VSub,
    ) -> bool {
        self.vs.same_fuel = SAME_FUEL;
        self.same_tm(e1, n1, s1, 1, e2, n2, s2, 1)
    }

    fn why(&mut self, code: usize) {
        if self.vs.why_code == u32::MAX {
            self.vs.why_code = code as u32;
        }
    }

    fn tk(&self, e: ExprId) -> usize {
        match self.st.node(e) {
            Expr::BVar(_) => 0,
            Expr::Sort(_) => 1,
            Expr::Const(..) => 2,
            Expr::App(..) => 3,
            Expr::Lam(_) => 4,
            Expr::Pi(_) => 5,
            Expr::Let(_) => 6,
            Expr::Lit(_) => 7,
            Expr::Proj(_) => 8,
            _ => 9,
        }
    }

    fn vk(&self, v: VId) -> usize {
        if v == VId::NONE {
            return 9;
        }
        match self.vs.a.node(v) {
            VNode::Sort(_) => 0,
            VNode::Pi(..) => 1,
            VNode::Lam(..) => 2,
            VNode::Neu(..) => 3,
            VNode::Small(..) => 4,
            VNode::Lit(_) => 5,
            VNode::Big(_) => 6,
            VNode::Susp(..) => 7,
            _ => 8,
        }
    }

    /// One step of the fuel. False if the fuel is spent or engine V stopped.
    fn same_step(&mut self) -> bool {
        if self.vs.same_fuel == 0 || self.vs.bad {
            self.why(500);
            return false;
        }
        self.vs.same_fuel -= 1;
        true
    }

    fn same_val(&mut self, a: VId, b: VId) -> bool {
        if a == b {
            return true;
        }
        if a == VId::NONE || b == VId::NONE || !self.same_step() {
            return false;
        }
        match (self.vs.a.node(a), self.vs.a.node(b)) {
            (VNode::Susp(e1, n1, s1), VNode::Susp(e2, n2, s2)) => {
                self.same_tm(e1, n1, s1, 0, e2, n2, s2, 0)
            }
            (VNode::Susp(e1, n1, s1), _) => self.same_val_tm(b, e1, n1, s1, 0),
            (_, VNode::Susp(e2, n2, s2)) => self.same_val_tm(a, e2, n2, s2, 0),
            (VNode::Neu(h1, p1), VNode::Neu(h2, p2)) => {
                let n = self.vs.a.spine_len(p1);
                if n != self.vs.a.spine_len(p2) {
                    self.why(480);
                    return false;
                }
                self.same_head(h1, h2) && self.same_args(p1, p2, n)
            }
            (VNode::Pi(d1, c1), VNode::Pi(d2, c2)) | (VNode::Lam(d1, c1), VNode::Lam(d2, c2)) => {
                c1.typed == c2.typed
                    && self.same_val(d1, d2)
                    && (c1 == c2
                        || self.same_tm(c1.body, c1.env, c1.sub, 1, c2.body, c2.env, c2.sub, 1))
            }
            (VNode::Sort(l1), VNode::Sort(l2)) => {
                let r = level::is_equivalent(&mut self.st, &mut self.lc, l1, l2);
                if !r {
                    self.why(481);
                }
                r
            }
            _ => {
                let c = 320 + self.vk(a) * 16 + self.vk(b);
                self.why(c);
                false
            }
        }
    }

    /// The first `n` arguments of two spines.
    fn same_args(&mut self, p1: VSpine, p2: VSpine, n: u32) -> bool {
        let mut ok = true;
        let mut i = 0;
        while ok && i < n {
            let x = self.vs.a.spine_arg(p1, i);
            let y = self.vs.a.spine_arg(p2, i);
            ok = self.same_val(x, y);
            i += 1;
        }
        ok
    }

    fn same_head(&mut self, h1: VHead, h2: VHead) -> bool {
        match (h1, h2) {
            (VHead::Local(..), VHead::Local(..)) => {
                if h1 != h2 {
                    self.why(482);
                }
                h1 == h2
            }
            (VHead::Const(c1, l1), VHead::Const(c2, l2)) => {
                if c1 != c2 {
                    self.why(483);
                    return false;
                }
                let r = l1 == l2 || self.is_def_eq_levels(l1, l2);
                if !r {
                    self.why(484);
                }
                r
            }
            (VHead::Proj(s1, i1, w1), VHead::Proj(s2, i2, w2)) => {
                s1 == s2 && i1 == i2 && self.same_val(w1, w2)
            }
            _ => {
                self.why(485);
                false
            }
        }
    }

    /// The value `a` against the term `e` under `n` and `s` with `k` binders of the walk. A value does not see the binders of the walk.
    fn same_val_tm(&mut self, a: VId, e: ExprId, n: VEnv, s: VSub, k: u32) -> bool {
        if a == VId::NONE || !self.same_step() {
            return false;
        }
        let t = self.st.node(e);
        if let Expr::BVar(j) = t {
            if j < k {
                return false;
            }
            let b = self.vs.a.env_get(n, j - k);
            return self.same_val(a, b);
        }
        match (self.vs.a.node(a), t) {
            (VNode::Susp(e1, n1, s1), _) => self.same_tm(e1, n1, s1, 0, e, n, s, k),
            (VNode::Neu(h, p), _) => {
                let r = self.vs.a.spine_len(p);
                self.same_neu_tm(h, p, r, e, n, s, k)
            }
            (VNode::Pi(d, c), Expr::Pi(b)) | (VNode::Lam(d, c), Expr::Lam(b)) => {
                !c.typed
                    && self.same_val_tm(d, b.dom, n, s, k)
                    && self.same_tm(c.body, c.env, c.sub, 1, b.body, n, s, k + 1)
            }
            (VNode::Sort(l1), Expr::Sort(l2)) => {
                let l2 = self.v_level(l2, s);
                l1 == l2 || level::is_equivalent(&mut self.st, &mut self.lc, l1, l2)
            }
            (VNode::Lit(l1), Expr::Lit(l2)) => l1 == l2,
            _ => {
                let c = 160 + self.vk(a) * 16 + self.tk(e);
                self.why(c);
                false
            }
        }
    }

    /// The neutral value with the head `h` and the first `r` arguments of the spine `p` against the term `e`.
    #[allow(clippy::too_many_arguments)]
    fn same_neu_tm(
        &mut self,
        h: VHead,
        p: VSpine,
        r: u32,
        e: ExprId,
        n: VEnv,
        s: VSub,
        k: u32,
    ) -> bool {
        if !self.same_step() {
            return false;
        }
        match self.st.node(e) {
            Expr::App(f, x) => {
                if r == 0 {
                    self.why(486);
                    return false;
                }
                let a = self.vs.a.spine_arg(p, r - 1);
                self.same_val_tm(a, x, n, s, k) && self.same_neu_tm(h, p, r - 1, f, n, s, k)
            }
            Expr::BVar(j) => {
                if j < k {
                    return false;
                }
                let b = self.vs.a.env_get(n, j - k);
                if b == VId::NONE {
                    return false;
                }
                match self.vs.a.node(b) {
                    VNode::Neu(h2, p2) => {
                        self.vs.a.spine_len(p2) == r
                            && self.same_head(h, h2)
                            && self.same_args(p, p2, r)
                    }
                    VNode::Susp(e2, n2, s2) => r == 0 && self.same_head_tm(h, e2, n2, s2, 0),
                    _ => false,
                }
            }
            _ => {
                if r != 0 {
                    let c = 240 + self.tk(e);
                    self.why(c);
                    return false;
                }
                self.same_head_tm(h, e, n, s, k)
            }
        }
    }

    fn same_head_tm(&mut self, h: VHead, e: ExprId, n: VEnv, s: VSub, k: u32) -> bool {
        match (h, self.st.node(e)) {
            (VHead::Const(c1, l1), Expr::Const(c2, l2)) => {
                if c1 != c2 {
                    self.why(487);
                    return false;
                }
                let l2 = self.v_levels(l2, s);
                let r = l1 == l2 || self.is_def_eq_levels(l1, l2);
                if !r {
                    self.why(488);
                }
                r
            }
            (VHead::Proj(s1, i1, w), Expr::Proj(pn)) => {
                s1 == pn.struct_name && i1 == pn.index && self.same_val_tm(w, pn.expr, n, s, k)
            }
            _ => {
                let c = 256 + self.tk(e);
                self.why(c);
                false
            }
        }
    }

    /// True if `e1` under `n1` and `s1` with `k1` binders of the walk and `e2` under `n2` and `s2` with `k2` binders are the same term. The innermost `min(k1, k2)` binders of the walk are shared. The other binders of the side with more binders are outside the other side.
    #[allow(clippy::too_many_arguments)]
    fn same_tm(
        &mut self,
        e1: ExprId,
        n1: VEnv,
        s1: VSub,
        k1: u32,
        e2: ExprId,
        n2: VEnv,
        s2: VSub,
        k2: u32,
    ) -> bool {
        if !self.same_step() {
            return false;
        }
        if e1 == e2 && k1 == k2 {
            let lp = self.st.flags(e1).has(Flags::HAS_LEVEL_PARAM);
            if (n1 == n2 || self.st.loose_range(e1) <= k1) && (s1 == s2 || !lp) {
                return true;
            }
        }
        let m = if k1 < k2 { k1 } else { k2 };
        match (self.st.node(e1), self.st.node(e2)) {
            (Expr::BVar(i), Expr::BVar(j)) => {
                if i < k1 || j < k2 {
                    i < m && j < m && i == j
                } else {
                    let a = self.vs.a.env_get(n1, i - k1);
                    let b = self.vs.a.env_get(n2, j - k2);
                    self.same_val(a, b)
                }
            }
            (Expr::BVar(i), _) => {
                i >= k1 && {
                    let a = self.vs.a.env_get(n1, i - k1);
                    self.same_val_tm(a, e2, n2, s2, k2)
                }
            }
            (_, Expr::BVar(j)) => {
                j >= k2 && {
                    let b = self.vs.a.env_get(n2, j - k2);
                    self.same_val_tm(b, e1, n1, s1, k1)
                }
            }
            (Expr::Sort(l1), Expr::Sort(l2)) => self.same_level(l1, s1, l2, s2),
            (Expr::Const(c1, ls1), Expr::Const(c2, ls2)) => {
                if c1 != c2 {
                    self.why(489);
                    return false;
                }
                let a = self.v_levels(ls1, s1);
                let b = self.v_levels(ls2, s2);
                let r = a == b || self.is_def_eq_levels(a, b);
                if !r {
                    self.why(490);
                }
                r
            }
            (Expr::App(f1, a1), Expr::App(f2, a2)) => {
                self.same_tm(a1, n1, s1, k1, a2, n2, s2, k2)
                    && self.same_tm(f1, n1, s1, k1, f2, n2, s2, k2)
            }
            (Expr::Lam(b1), Expr::Lam(b2)) | (Expr::Pi(b1), Expr::Pi(b2)) => {
                self.same_tm(b1.dom, n1, s1, k1, b2.dom, n2, s2, k2)
                    && self.same_tm(b1.body, n1, s1, k1 + 1, b2.body, n2, s2, k2 + 1)
            }
            (Expr::Lit(a), Expr::Lit(b)) => a == b,
            (Expr::Proj(p1), Expr::Proj(p2)) => {
                p1.struct_name == p2.struct_name
                    && p1.index == p2.index
                    && self.same_tm(p1.expr, n1, s1, k1, p2.expr, n2, s2, k2)
            }
            _ => {
                let c = self.tk(e1) * 16 + self.tk(e2);
                self.why(c);
                false
            }
        }
    }

    fn same_level(&mut self, l1: LevelId, s1: VSub, l2: LevelId, s2: VSub) -> bool {
        let a = self.v_level(l1, s1);
        let b = self.v_level(l2, s2);
        a == b || level::is_equivalent(&mut self.st, &mut self.lc, a, b)
    }
}
