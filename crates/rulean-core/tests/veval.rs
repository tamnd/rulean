//! Tests of the evaluation of engine V (spec perf/19.4 and 19.5). Each test builds a small environment by hand.

use rulean_core::env::{ConstInfo, ConstKind, CtorInfo};
use rulean_core::tc::Checker;
use rulean_core::vvalue::{VHead, VId, VNode, VSpine};
use rulean_format::Safety;
use rulean_store::{BinderInfo, ExprId, NameId, Store};

struct T {
    c: Checker,
}

impl T {
    fn new() -> T {
        let mut c = Checker::new(Store::new());
        c.begin(Vec::new(), Safety::Safe);
        c.vs.make_ready();
        T { c }
    }
    fn name(&mut self, s: &str) -> NameId {
        let mut n = self.c.st.anon();
        for part in s.split('.') {
            n = self.c.st.name_str_bytes(n, part.as_bytes());
        }
        n
    }
    fn sort(&mut self) -> ExprId {
        let l = self.c.st.level_zero();
        self.c.st.mk_sort(l)
    }
    fn k(&mut self, s: &str) -> ExprId {
        let n = self.name(s);
        let ls = self.c.st.level_list_empty();
        self.c.st.mk_const(n, ls)
    }
    fn app(&mut self, f: ExprId, args: &[ExprId]) -> ExprId {
        self.c.st.mk_apps(f, args)
    }
    fn bv(&mut self, i: u32) -> ExprId {
        self.c.st.mk_bvar(i)
    }
    fn lam(&mut self, ty: ExprId, body: ExprId) -> ExprId {
        let n = self.name("x");
        self.c.st.mk_lam(n, BinderInfo::Default, ty, body)
    }
    fn eval(&mut self, e: ExprId) -> VId {
        let v = self.c.v_eval_closed(e);
        assert!(!self.c.vs.bad, "engine V stopped");
        self.c.v_force(v)
    }
    /// The value of the constant `s` with no arguments.
    fn konst(&mut self, s: &str) -> VId {
        let e = self.k(s);
        self.eval(e)
    }
}

#[test]
fn beta_gives_the_argument() {
    let mut t = T::new();
    let ty = t.k("A");
    let x = t.bv(1);
    let inner = t.lam(ty, x);
    let f = t.lam(ty, inner);
    let a = t.k("a");
    let b = t.k("b");
    let e = t.app(f, &[a, b]);
    let v = t.eval(e);
    assert_eq!(v, t.konst("a"));
}

#[test]
fn a_spine_is_hash_consed() {
    let mut t = T::new();
    let f = t.k("f");
    let a = t.k("a");
    let b = t.k("b");
    let e1 = t.app(f, &[a, b]);
    let v1 = t.eval(e1);
    // The same application through a beta step.
    let ty = t.k("A");
    let x = t.bv(0);
    let fx = t.app(f, &[x, b]);
    let g = t.lam(ty, fx);
    let e2 = t.app(g, &[a]);
    let v2 = t.eval(e2);
    assert_eq!(v1, v2);
    match t.c.vs.a.node(v1) {
        VNode::Neu(VHead::Const(..), sp) => assert_eq!(t.c.vs.a.spine_len(sp), 2),
        n => panic!("not a neutral value: {n:?}"),
    }
}

#[test]
fn let_is_zeta_reduced() {
    let mut t = T::new();
    let ty = t.k("A");
    let a = t.k("a");
    let f = t.k("f");
    let x = t.bv(0);
    let body = t.app(f, &[x]);
    let n = t.name("x");
    let e = t.c.st.mk_let(n, ty, a, body);
    let v = t.eval(e);
    let fa = t.app(f, &[a]);
    let w = t.eval(fa);
    assert_eq!(v, w);
}

#[test]
fn an_unused_argument_is_not_evaluated() {
    let mut t = T::new();
    let ty = t.k("A");
    let a = t.k("a");
    let f = t.lam(ty, a);
    // The argument applies a sort, so its evaluation makes engine V stop.
    let s = t.sort();
    let bad = t.app(s, &[a]);
    let e = t.app(f, &[bad]);
    let v = t.eval(e);
    assert_eq!(v, t.konst("a"));
    assert_eq!(t.c.vs.stats.skipped_args, 1);
}

#[test]
fn pruned_closures_with_the_same_entries_are_equal() {
    // (fun z x => fun y => x) b a and (fun z x => fun y => x) c a give the same closure, because the closure keeps only x.
    let mut t = T::new();
    let ty = t.k("A");
    let x = t.bv(1);
    let ly = t.lam(ty, x);
    let lx = t.lam(ty, ly);
    let lz = t.lam(ty, lx);
    let a = t.k("a");
    let b = t.k("b");
    let c = t.k("c");
    let e1 = t.app(lz, &[b, a]);
    let e2 = t.app(lz, &[c, a]);
    let v1 = t.eval(e1);
    let v2 = t.eval(e2);
    assert_eq!(v1, v2);
    match t.c.vs.a.node(v1) {
        VNode::Lam(_, clo) => assert_eq!(t.c.vs.a.env_len(clo.env), 1),
        n => panic!("not a lambda: {n:?}"),
    }
    // A closure that reads the second entry and not the first has a hole in the first entry.
    let z = t.bv(2);
    let ly2 = t.lam(ty, z);
    let lx2 = t.lam(ty, ly2);
    let lz2 = t.lam(ty, lx2);
    let e3 = t.app(lz2, &[a, b]);
    let e4 = t.app(lz2, &[a, c]);
    let v3 = t.eval(e3);
    let v4 = t.eval(e4);
    assert_eq!(v3, v4);
    match t.c.vs.a.node(v3) {
        VNode::Lam(_, clo) => {
            let e = clo.env;
            assert_eq!(t.c.vs.a.env_len(e), 2);
            let h = t.c.vs.a.env_get(e, 0);
            assert_eq!(t.c.vs.a.node(h), VNode::Hole);
        }
        n => panic!("not a lambda: {n:?}"),
    }
}

#[test]
fn the_eval_memo_gives_the_same_value() {
    let mut t = T::new();
    let f = t.k("f");
    let a = t.k("a");
    let fa = t.app(f, &[a]);
    let ffa = t.app(f, &[fa]);
    let v1 = t.eval(ffa);
    let hits = t.c.vs.stats.eval_hits;
    let v2 = t.eval(ffa);
    assert_eq!(v1, v2);
    assert!(t.c.vs.stats.eval_hits > hits);
}

#[test]
fn projection_of_a_constructor_reduces() {
    let mut t = T::new();
    let s = t.sort();
    let pair = t.name("P");
    let mk = t.name("P.mk");
    t.c.env.add(ConstInfo {
        name: mk,
        lparams: Vec::new(),
        ty: s,
        safety: Safety::Safe,
        kind: ConstKind::Ctor(CtorInfo {
            induct: pair,
            cidx: 0,
            nparams: 1,
            nfields: 2,
        }),
    });
    let k = t.k("P.mk");
    let p = t.k("A");
    let a = t.k("a");
    let b = t.k("b");
    let e = t.app(k, &[p, a, b]);
    let e1 = t.c.st.mk_proj(pair, 1, e);
    let v = t.eval(e1);
    assert_eq!(v, t.konst("b"));
    // A projection of a value that is not a constructor application is stuck.
    let e2 = t.c.st.mk_proj(pair, 0, a);
    let w = t.eval(e2);
    match t.c.vs.a.node(w) {
        VNode::Neu(VHead::Proj(n, 0, _), sp) => {
            assert_eq!(n, pair);
            assert_eq!(sp, VSpine::NIL);
        }
        n => panic!("not a stuck projection: {n:?}"),
    }
}

#[test]
fn session_limit_is_a_part_of_the_budget() {
    use rulean_core::vcheck::{V_SESSION_BYTES, V_SESSION_MAX, v_session_limit};
    // No budget gives the largest limit.
    assert_eq!(v_session_limit(usize::MAX, 1), V_SESSION_MAX);
    // One eighth of the budget for each worker, from the smallest to the largest limit.
    assert_eq!(v_session_limit(8 << 30, 1), 1 << 30);
    assert_eq!(v_session_limit(64 << 30, 1), V_SESSION_MAX);
    assert_eq!(v_session_limit(16 << 30, 4), V_SESSION_BYTES);
    assert_eq!(v_session_limit(1 << 30, 1), V_SESSION_BYTES);
    // Zero workers counts as one.
    assert_eq!(v_session_limit(8 << 30, 0), 1 << 30);
}
