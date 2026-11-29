//! Tests of the inference and the equality of engine V (spec perf/19.6 to 19.8). Each test builds a small environment by hand. Engine V only accepts, so a wrong check must give false and never true.

use rulean_core::env::{ConstInfo, ConstKind};
use rulean_core::tc::Checker;
use rulean_format::{Hints, Safety};
use rulean_store::{BinderInfo, ExprId, NameId, Store};

struct T {
    c: Checker,
}

impl T {
    fn new() -> T {
        let mut c = Checker::new(Store::new());
        c.begin(Vec::new(), Safety::Safe);
        T { c }
    }
    fn name(&mut self, s: &str) -> NameId {
        let mut n = self.c.st.anon();
        for part in s.split('.') {
            n = self.c.st.name_str_bytes(n, part.as_bytes());
        }
        n
    }
    fn ty(&mut self) -> ExprId {
        let z = self.c.st.level_zero();
        let l = self.c.st.level_succ(z);
        self.c.st.mk_sort(l)
    }
    fn k(&mut self, s: &str) -> ExprId {
        let n = self.name(s);
        let ls = self.c.st.level_list_empty();
        self.c.st.mk_const(n, ls)
    }
    fn bv(&mut self, i: u32) -> ExprId {
        self.c.st.mk_bvar(i)
    }
    fn lam(&mut self, ty: ExprId, body: ExprId) -> ExprId {
        let n = self.name("x");
        self.c.st.mk_lam(n, BinderInfo::Default, ty, body)
    }
    fn pi(&mut self, ty: ExprId, body: ExprId) -> ExprId {
        let n = self.name("x");
        self.c.st.mk_pi(n, BinderInfo::Default, ty, body)
    }
    fn add(&mut self, s: &str, ty: ExprId, kind: ConstKind) {
        let name = self.name(s);
        self.c.env.add(ConstInfo {
            name,
            lparams: Vec::new(),
            ty,
            safety: Safety::Safe,
            kind,
        });
    }
    /// The axioms `A : Type`, `a : A`, `B : Type` and `f : A -> A`.
    fn base(&mut self) {
        let t = self.ty();
        self.add("A", t, ConstKind::Axiom);
        self.add("B", t, ConstKind::Axiom);
        let a = self.k("A");
        self.add("a", a, ConstKind::Axiom);
        let aa = self.pi(a, a);
        self.add("f", aa, ConstKind::Axiom);
    }
}

#[test]
fn the_identity_has_its_type() {
    let mut t = T::new();
    t.base();
    let a = t.k("A");
    let x = t.bv(0);
    let id = t.lam(a, x);
    let ty = t.pi(a, a);
    assert!(t.c.v_check_type(ty));
    assert!(t.c.v_check_value(id, ty));
    assert_eq!(t.c.vs.stats.accepted, 2);
}

#[test]
fn an_application_has_the_codomain() {
    let mut t = T::new();
    t.base();
    let f = t.k("f");
    let a = t.k("a");
    let fa = t.c.st.mk_apps(f, &[a]);
    let ffa = t.c.st.mk_apps(f, &[fa]);
    let ty = t.k("A");
    assert!(t.c.v_check_value(ffa, ty));
}

#[test]
fn a_definition_unfolds_in_the_equality() {
    // d := A, and a : d is checked against the type A.
    let mut t = T::new();
    t.base();
    let ty = t.ty();
    let a = t.k("A");
    t.add(
        "d",
        ty,
        ConstKind::Defn {
            value: a,
            hints: Hints::Regular(1),
        },
    );
    let d = t.k("d");
    let x = t.bv(0);
    // fun (x : d) => x has the type A -> A.
    let id = t.lam(d, x);
    let aa = t.pi(a, a);
    assert!(t.c.v_check_value(id, aa));
}

#[test]
fn a_wrong_value_is_declined() {
    let mut t = T::new();
    t.base();
    let a = t.k("a");
    let b = t.k("B");
    assert!(!t.c.v_check_value(a, b));
    assert_eq!(t.c.vs.stats.declined, 1);
    // An application of a value that is not a function is declined.
    let aa = t.c.st.mk_apps(a, &[a]);
    let ta = t.k("A");
    assert!(!t.c.v_check_value(aa, ta));
    // A loose bound variable is declined.
    let x = t.bv(0);
    assert!(!t.c.v_check_value(x, ta));
    assert_eq!(t.c.vs.stats.accepted, 0);
}

#[test]
fn a_shorter_environment_resets_the_state() {
    let mut t = T::new();
    t.base();
    let a = t.k("a");
    let ta = t.k("A");
    assert!(t.c.v_check_value(a, ta));
    let resets = t.c.vs.stats.resets;
    t.c.env.set_cut(2);
    // The constant a is after the cut, so engine V must not accept from a memo.
    assert!(!t.c.v_check_value(a, ta));
    assert!(t.c.vs.stats.resets > resets);
}
