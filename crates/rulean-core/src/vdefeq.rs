//! Definitional equality of engine V (spec perf/19.8).
//!
//! `v_eq(a, b, d)` gives true if engine V finds that the values `a` and `b` are definitionally equal at depth `d`. A false result only means that engine V did not find the equality, because engine V only accepts. Engine R then checks the declaration again.
//!
//! The steps are: the same handle; the equality cache; `whnf_core` of both sides and the compare of the structure; proof irrelevance; lazy delta, with the side of the larger definitional height first; eta for a lambda and a neutral value. The cache key is the pair of handles. The locals are canonical, so a cache entry under a local is valid in each context.

use rulean_format::Hints;
use rulean_store::{Base, Literal};

use crate::level;
use crate::source::Source;
use crate::tc::Checker;
use crate::veval::{V_MAX_DEPTH, eq_slot};
use crate::vvalue::{VClo, VHead, VId, VNode, VSpine};

/// The largest number of lazy delta steps of one `v_eq` call.
const DELTA_STEPS: u32 = 10_000;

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
        if self.vs.eq_r[slot] != 0 && self.vs.eq_a[slot] == x.0 && self.vs.eq_b[slot] == y.0 {
            self.vs.stats.eq_hits += 1;
            return self.vs.eq_r[slot] == 1;
        }
        if self.vs.depth >= V_MAX_DEPTH {
            self.v_stop();
            return false;
        }
        self.vs.stats.eqs += 1;
        self.vs.depth += 1;
        let r = self.v_eq_core(a, b, d);
        self.vs.depth -= 1;
        if !self.vs.bad {
            self.vs.eq_fills += 1;
            self.vs.eq_a[slot] = x.0;
            self.vs.eq_b[slot] = y.0;
            self.vs.eq_r[slot] = if r { 1 } else { 2 };
        }
        r && !self.vs.bad
    }

    fn v_eq_core(&mut self, a: VId, b: VId, d: u32) -> bool {
        let mut x = self.v_whnf_core(a);
        let mut y = self.v_whnf_core(b);
        if self.vs.bad {
            return false;
        }
        if x == y || self.v_eq_struct(x, y, d) {
            return true;
        }
        // Proof irrelevance, before lazy delta as in engine R, so that two proofs of the same proposition do not unfold.
        let pi = self.v_proof_irrel(x, y, d);
        if pi != 0 || self.vs.bad {
            return pi == 1 && !self.vs.bad;
        }
        // Lazy delta: unfold the side with the larger height, or both sides if the heights are the same.
        let mut steps = 0;
        let mut done = false;
        let mut found = false;
        while !done && !self.vs.bad {
            let hx = self.v_height(x);
            let hy = self.v_height(y);
            if hx == 0 && hy == 0 {
                done = true;
            } else if steps >= DELTA_STEPS {
                self.v_stop();
                done = true;
            } else {
                steps += 1;
                if hx >= hy {
                    let u = self.v_unfold(x);
                    x = self.v_whnf_core(u);
                }
                if hy >= hx {
                    let u = self.v_unfold(y);
                    y = self.v_whnf_core(u);
                }
                if !self.vs.bad && (x == y || self.v_eq_struct(x, y, d)) {
                    found = true;
                    done = true;
                }
            }
        }
        if found {
            return true;
        }
        if self.vs.bad {
            return false;
        }
        // Projections whose structure reduces with delta.
        let x2 = self.v_whnf(x);
        let y2 = self.v_whnf(y);
        if self.vs.bad {
            return false;
        }
        if (x2 != x || y2 != y) && (x2 == y2 || self.v_eq_struct(x2, y2, d)) {
            return true;
        }
        self.v_eq_eta(x2, y2, d) || self.v_eq_eta(y2, x2, d)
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
            (VNode::Lit(Literal::Nat(n1)), VNode::Lit(Literal::Nat(n2))) => {
                self.st.nat(n1) == self.st.nat(n2)
            }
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
        let mut x = s1;
        let mut y = s2;
        let mut ok = true;
        while ok && x != VSpine::NIL && x != y {
            let a = self.vs.a.spine_last(x);
            let b = self.vs.a.spine_last(y);
            ok = self.v_eq(a, b, d);
            x = self.vs.a.spine_prefix(x);
            y = self.vs.a.spine_prefix(y);
        }
        ok
    }
}
