//! Tests of the store: hash-consing, side records, names, levels and literals.

use rulean_nat::Nat;
use rulean_store::{
    BinderInfo, Expr, ExprId, Flags, Kind, Level, Literal, Name, SATURATED, Store, Tier,
};

fn name<B: rulean_store::Base>(s: &mut Store<B>, dotted: &str) -> rulean_store::NameId {
    let mut n = s.anon();
    for part in dotted.split('.') {
        n = s.name_str_bytes(n, part.as_bytes());
    }
    n
}

#[test]
fn equal_terms_have_equal_handles() {
    let mut s = Store::new();
    let nat = name(&mut s, "Nat");
    let empty = s.level_list_empty();
    let c1 = s.mk_const(nat, empty);
    let c2 = s.mk_const(nat, empty);
    assert_eq!(c1, c2);
    let x = s.anon();
    let b0 = s.mk_bvar(0);
    let id1 = s.mk_lam(x, BinderInfo::Default, c1, b0);
    let id2 = s.mk_lam(x, BinderInfo::Default, c2, b0);
    assert_eq!(id1, id2);
    // The binder information is part of the node.
    let id3 = s.mk_lam(x, BinderInfo::Implicit, c1, b0);
    assert_ne!(id1, id3);
    // A pi with the same fields is a different node.
    let p = s.mk_pi(x, BinderInfo::Default, c1, b0);
    assert_ne!(id1, p);
    assert_eq!(p.kind(), Kind::Pi);
    assert_eq!(p.tier(), Tier::Frozen);
    assert_eq!(
        s.node(id1),
        Expr::Lam(rulean_store::Binder {
            name: x,
            info: BinderInfo::Default,
            dom: c1,
            body: b0
        })
    );
    let a1 = s.mk_app(id1, c1);
    let a2 = s.mk_app(id2, c2);
    assert_eq!(a1, a2);
    assert_eq!(s.expr_count(Kind::App), 1);
    assert_eq!(s.expr_total(), 6);
}

#[test]
fn bvar_zero_is_found_again() {
    // ExprId(0) is the handle of the first bound variable node. The lookup must find it like any other node.
    let mut s = Store::new();
    let b0 = s.mk_bvar(0);
    assert_eq!(b0, ExprId(0));
    assert_eq!(s.mk_bvar(0), b0);
    assert_eq!(s.expr_count(Kind::BVar), 1);
}

#[test]
fn loose_ranges_and_flags() {
    let mut s = Store::new();
    let x = s.anon();
    let b0 = s.mk_bvar(0);
    let b2 = s.mk_bvar(2);
    assert_eq!(s.loose_range(b0), 1);
    assert_eq!(s.loose_range(b2), 3);
    let app = s.mk_app(b0, b2);
    assert_eq!(s.loose_range(app), 3);
    let ty = s.mk_sort(s.level_zero());
    assert!(s.is_closed(ty));
    let lam = s.mk_lam(x, BinderInfo::Default, ty, app);
    assert_eq!(s.loose_range(lam), 2);
    let lam2 = s.mk_lam(x, BinderInfo::Default, ty, lam);
    let lam3 = s.mk_lam(x, BinderInfo::Default, ty, lam2);
    assert!(s.is_closed(lam3));
    // The domain is outside the binder.
    let pi = s.mk_pi(x, BinderInfo::Default, b0, ty);
    assert_eq!(s.loose_range(pi), 1);
    let let_ = s.mk_let(x, ty, b0, b0);
    assert_eq!(s.loose_range(let_), 1);
    assert!(s.flags(let_).has(Flags::HAS_LET));
    assert!(!s.flags(lam).has(Flags::HAS_LET));
    assert!(s.flags(let_).has(Flags::HAS_BINDER));
    assert!(s.flags(lam).has(Flags::HAS_BINDER));
    assert!(s.flags(pi).has(Flags::HAS_BINDER));
    assert!(!s.flags(app).has(Flags::HAS_BINDER));
    // A large index saturates, and a saturated range stays saturated under binders.
    let big = s.mk_bvar(u32::MAX);
    assert_eq!(s.loose_range(big), SATURATED);
    let under = s.mk_lam(x, BinderInfo::Default, ty, big);
    assert_eq!(s.loose_range(under), SATURATED);
    let near = s.mk_bvar(SATURATED - 2);
    assert_eq!(s.loose_range(near), SATURATED - 1);
}

#[test]
fn level_params_and_free_variables_set_flags() {
    let mut s = Store::new();
    let u = name(&mut s, "u");
    let pu = s.level_param(u);
    let z = s.level_zero();
    let one = s.level_succ(z);
    let m = s.level_max(one, pu);
    assert!(s.level_has_param(m));
    assert!(!s.level_has_param(one));
    let sort_u = s.mk_sort(m);
    let sort_1 = s.mk_sort(one);
    assert!(s.flags(sort_u).has(Flags::HAS_LEVEL_PARAM));
    assert!(!s.flags(sort_1).has(Flags::HAS_LEVEL_PARAM));
    let list = s.level_list(&[one, pu]);
    assert_eq!(s.level_list_items(list), &[one, pu]);
    assert_eq!(s.level_list(&[one, pu]), list);
    assert_ne!(s.level_list(&[pu, one]), list);
    assert_eq!(s.level_list(&[]), s.level_list_empty());
    let list_name = name(&mut s, "List");
    let c = s.mk_const(list_name, list);
    assert!(s.flags(c).has(Flags::HAS_LEVEL_PARAM));
    let fv = s.mk_fvar(0, sort_1);
    assert!(s.flags(fv).has(Flags::HAS_FVAR));
    assert!(s.is_closed(fv));
    let app = s.mk_app(c, fv);
    assert!(s.flags(app).has(Flags::HAS_FVAR | Flags::HAS_LEVEL_PARAM));
    assert_eq!(s.level(m), Level::Max(one, pu));
    assert_eq!(s.level(pu), Level::Param(u));
    assert_eq!(s.level_imax(one, pu), s.level_imax(one, pu));
    assert_ne!(s.level_imax(one, pu), m);
}

#[test]
fn names() {
    let mut s = Store::new();
    let a = name(&mut s, "Lean.Meta.foo");
    let b = name(&mut s, "Lean.Meta.foo");
    assert_eq!(a, b);
    let c = s.name_num(a, 3);
    assert_eq!(s.name_num(a, 3), c);
    assert_ne!(s.name_num(a, 4), c);
    assert_eq!(s.name_text(c), b"Lean.Meta.foo.3");
    assert_eq!(s.name_text(s.anon()), b"[anonymous]");
    let Name::Num(pre, 3) = s.name(c) else {
        panic!("not a number name")
    };
    assert_eq!(pre, a);
    // A string part and a number part with the same text are different names.
    let anon = s.anon();
    let s3 = s.name_str_bytes(anon, b"3");
    let n3 = s.name_num(anon, 3);
    assert_ne!(s3, n3);
    // anon, Lean, Lean.Meta, Lean.Meta.foo, foo.3, foo.4, "3" and 3.
    assert_eq!(s.name_count(), 8);
}

#[test]
fn literals() {
    let mut s = Store::new();
    let big = Nat::from_limbs(vec![1, 2, 3]);
    let n1 = s.intern_nat(big.clone());
    let n2 = s.intern_nat(big.clone());
    assert_eq!(n1, n2);
    assert_eq!(s.nat(n1), &big);
    // Two numbers that differ only above 2^64 must have different hashes (spec 04.2.3).
    let other = s.intern_nat(Nat::from_limbs(vec![1, 2, 4]));
    assert_ne!(s.nat_hash(n1), s.nat_hash(other));
    let e1 = s.mk_nat_lit(n1);
    assert_eq!(s.mk_nat_lit(n2), e1);
    assert!(s.flags(e1).has(Flags::HAS_LIT));
    let hello = s.intern_str("héllo".as_bytes());
    let e2 = s.mk_str_lit(hello);
    assert_ne!(e1, e2);
    assert_eq!(s.node(e2), Expr::Lit(Literal::Str(hello)));
    assert_eq!(s.str_bytes(hello), "héllo".as_bytes());
    // The literal 3 and the string "3" are different nodes.
    let three = s.intern_nat(Nat::from_u64(3));
    let three_s = s.intern_str(b"3");
    assert_ne!(s.mk_nat_lit(three), s.mk_str_lit(three_s));
}

#[test]
fn hashes_are_structural_and_deterministic() {
    // Two stores that make the same term in a different order give the term the same hash, but maybe other handles.
    let mut s1 = Store::new();
    let mut s2 = Store::new();
    let n1 = name(&mut s1, "f");
    let _ = name(&mut s2, "unused");
    let n2 = name(&mut s2, "f");
    let e1 = s1.mk_bvar(5);
    let _ = s2.mk_bvar(9);
    let e2 = s2.mk_bvar(5);
    assert_ne!(e1, e2);
    let el = s1.level_list_empty();
    let c1 = s1.mk_const(n1, el);
    let el2 = s2.level_list_empty();
    let c2 = s2.mk_const(n2, el2);
    let a1 = s1.mk_app(c1, e1);
    let a2 = s2.mk_app(c2, e2);
    assert_eq!(s1.hash(a1), s2.hash(a2));
}

#[test]
fn many_nodes() {
    let mut s = Store::new();
    let x = s.anon();
    let z = s.level_zero();
    let ty = s.mk_sort(z);
    let mut e = ty;
    let mut made = Vec::new();
    for i in 0..20_000u32 {
        let b = s.mk_bvar(i % 50);
        e = if i % 3 == 0 {
            s.mk_app(e, b)
        } else {
            s.mk_lam(x, BinderInfo::Default, ty, e)
        };
        made.push(e);
    }
    // Making the terms again gives the same handles and no new nodes.
    let total = s.expr_total();
    let mut e2 = ty;
    for (i, want) in made.iter().enumerate() {
        let b = s.mk_bvar(i as u32 % 50);
        e2 = if i % 3 == 0 {
            s.mk_app(e2, b)
        } else {
            s.mk_lam(x, BinderInfo::Default, ty, e2)
        };
        assert_eq!(e2, *want);
    }
    assert_eq!(s.expr_total(), total);
    assert!(!s.is_full());
    let m = s.memory();
    assert!(m.exprs > 0 && m.tables > 0);
    assert_eq!(
        m.total(),
        m.exprs + m.names + m.strings + m.levels + m.nats + m.tables
    );
}

#[test]
fn scratch_tier() {
    let mut s = Store::new();
    let nat = name(&mut s, "Nat");
    let empty = s.level_list_empty();
    let c = s.mk_const(nat, empty);
    let x = s.anon();
    let b0 = s.mk_bvar(0);
    let lam = s.mk_lam(x, BinderInfo::Default, c, b0);
    let frozen = s.expr_total();
    s.set_scratch(true);
    assert!(s.uses_scratch());
    // A node that is in the frozen tier keeps its frozen handle.
    assert_eq!(s.mk_lam(x, BinderInfo::Default, c, b0), lam);
    // A new node with frozen fields goes to the scratch tier.
    let a = s.mk_app(lam, c);
    assert_eq!(a.tier(), Tier::Scratch);
    assert_eq!(s.mk_app(lam, c), a);
    assert_eq!(s.node(a), Expr::App(lam, c));
    // A node with a scratch field also goes to the scratch tier, and its side record covers the field.
    let f = s.mk_fvar(0, c);
    assert_eq!(f.tier(), Tier::Scratch);
    let af = s.mk_app(a, f);
    assert_eq!(af.tier(), Tier::Scratch);
    assert!(s.flags(af).has(Flags::HAS_FVAR));
    assert_eq!(s.hash(a), {
        let mut t = Store::new();
        let nat = name(&mut t, "Nat");
        let empty = t.level_list_empty();
        let c = t.mk_const(nat, empty);
        let x = t.anon();
        let b0 = t.mk_bvar(0);
        let lam = t.mk_lam(x, BinderInfo::Default, c, b0);
        let a = t.mk_app(lam, c);
        t.hash(a)
    });
    assert_eq!(s.expr_total(), frozen);
    assert_eq!(s.scratch_total(), 3);
    s.clear_scratch();
    assert!(!s.uses_scratch());
    assert_eq!(s.scratch_total(), 0);
    // After the clear, the same term is made again in the frozen tier.
    let a2 = s.mk_app(lam, c);
    assert_eq!(a2.tier(), Tier::Frozen);
    assert_eq!(s.expr_total(), frozen + 1);
    // A second declaration with scratch on finds the frozen node.
    s.set_scratch(true);
    assert_eq!(s.mk_app(lam, c), a2);
    s.clear_scratch();
}

#[test]
fn a_scratch_handle_is_not_used_again_after_a_clear() {
    let mut s = Store::new();
    let nat = name(&mut s, "Nat");
    let empty = s.level_list_empty();
    let c = s.mk_const(nat, empty);
    let g0 = s.scratch_gen();
    s.set_scratch(true);
    let b7 = s.mk_bvar(7);
    let a1 = s.mk_app(c, b7);
    assert_eq!(a1.tier(), Tier::Scratch);
    s.clear_scratch();
    // The next declaration makes other scratch terms. Their handles are new, and each handle gives its own term.
    s.set_scratch(true);
    let b8 = s.mk_bvar(8);
    let a2 = s.mk_app(c, b8);
    assert_eq!(a2.tier(), Tier::Scratch);
    assert_ne!(b8, b7);
    assert_ne!(a2, a1);
    assert_eq!(s.node(b8), Expr::BVar(8));
    assert_eq!(s.node(a2), Expr::App(c, b8));
    assert_eq!(s.scratch_total(), 2);
    // The same term in the same declaration has the same handle.
    assert_eq!(s.mk_app(c, b8), a2);
    assert_eq!(s.hash(a2), s.side(a2).hash);
    s.clear_scratch();
    assert_eq!(s.scratch_gen(), g0);
}

#[test]
fn memory_budget_makes_the_store_full() {
    let mut s = Store::new();
    assert_eq!(s.max_bytes(), usize::MAX);
    let start = s.memory().total();
    s.set_max_bytes(start + (64 << 10));
    let mut i = 0u32;
    while !s.is_full() && i < 1_000_000 {
        s.mk_bvar(i);
        i += 1;
    }
    assert!(s.is_full(), "the budget did not stop the store");
    // The store stops before an array grows past the budget, so the measure stays below it.
    assert!(s.memory().total() <= start + (64 << 10));
    // The store keeps the size of the growth that went over the budget.
    assert!(s.memory().total() + s.full_need() > start + (64 << 10));
    // The same nodes with no budget fit.
    let mut s = Store::new();
    for j in 0..i {
        s.mk_bvar(j);
    }
    assert!(!s.is_full());
    // A large literal also counts.
    let mut s = Store::new();
    s.intern_nat(Nat::from_u64(1));
    s.set_max_bytes(s.memory().total() + 4096);
    let big = Nat::from_limbs(vec![u64::MAX; 1024]);
    s.intern_nat(big);
    assert!(s.is_full());
    // A literal is not the growth of an expression tier.
    assert_eq!(s.full_need(), 0);
}

#[test]
fn frozen_arrays_count_by_length() {
    // A frozen node adds the bytes of its node and its side record, also when the array grows (spec perf/16.3).
    let mut s = Store::new();
    let mut i = 0u32;
    while i < 5000 {
        let before = s.memory().exprs;
        s.mk_bvar(i);
        assert_eq!(s.memory().exprs - before, 12, "bvar {i}");
        i += 1;
    }
    // The scratch tier counts by capacity, so a growth there adds more than one node.
    s.set_scratch(true);
    let before = s.memory().exprs;
    s.mk_bvar(i);
    assert!(s.memory().exprs - before > 12);
}

#[test]
fn room_for_stops_before_the_store_is_full() {
    let mut s = Store::new();
    let first = s.mk_bvar(0);
    let start = s.memory().total();
    s.set_max_bytes(start + (64 << 10));
    let mut i = 1u32;
    while s.room_for(first.kind()) && i < 1_000_000 {
        s.mk_bvar(i);
        i += 1;
    }
    assert!(!s.room_for(first.kind()), "the budget gave no stop");
    // A caller that asks first does not make the store full.
    assert!(!s.is_full());
    s.mk_bvar(i);
    assert!(s.is_full());
}

#[test]
fn probe_stats_count_the_walks() {
    let mut s = Store::new();
    let before = s.probe_stats();
    let b0 = s.mk_bvar(0);
    let b1 = s.mk_bvar(1);
    let a = s.mk_app(b0, b1);
    // The second call finds the node in the front cache of `mk_app`, so it does not walk the table.
    assert_eq!(s.mk_app(b0, b1), a);
    let p = s.probe_stats();
    assert_eq!(p.walks - before.walks, 3);
    assert_eq!(p.hits - before.hits, 0);
    // A change of the tier empties the front cache, so the next call walks the frozen table and finds the node there.
    s.set_scratch(true);
    assert_eq!(s.mk_app(b0, b1), a);
    let p = s.probe_stats();
    assert_eq!(p.walks - before.walks, 4);
    assert_eq!(p.hits - before.hits, 1);
    // Each walk reads at least one slot, and the hit compares one full node.
    assert!(p.slots - before.slots >= 4);
    assert!(p.compares - before.compares >= 1);
}

#[test]
fn an_app_of_the_scratch_tier_has_a_new_handle_after_the_clear() {
    let mut s = Store::new();
    let b0 = s.mk_bvar(0);
    let b1 = s.mk_bvar(1);
    s.set_scratch(true);
    let a = s.mk_app(b0, b1);
    assert_eq!(a.tier(), Tier::Scratch);
    s.clear_scratch();
    // The front cache does not keep the old scratch handle, so the node goes to the frozen tier.
    let f = s.mk_app(b0, b1);
    assert_eq!(f.tier(), Tier::Frozen);
    s.set_scratch(true);
    assert_eq!(s.mk_app(b0, b1), f);
}

/// Makes `n` bvar nodes and the apps of each pair of neighbours, and gives the handles.
fn build(s: &mut Store, n: u32) -> Vec<ExprId> {
    let mut ids = Vec::new();
    for i in 0..n {
        ids.push(s.mk_bvar(i));
    }
    for i in 1..n as usize {
        let a = s.mk_app(ids[i - 1], ids[i]);
        ids.push(a);
    }
    ids
}

#[test]
fn reserve_exprs_changes_the_room_and_not_the_nodes() {
    let mut plain = Store::new();
    let want = build(&mut plain, 3000);
    let grown = plain.memory().tables;
    let mut s = Store::new();
    let before = s.memory().tables;
    s.reserve_exprs(6000);
    let reserved = s.memory().tables;
    assert!(reserved > before, "the call made no room");
    assert_eq!(build(&mut s, 3000), want);
    // The table had the room, so it did not grow.
    assert_eq!(s.memory().tables, reserved);
    assert!(reserved >= grown);
    // A table with a node, an estimate past the limit, and an estimate over the budget change nothing.
    s.reserve_exprs(1 << 20);
    assert_eq!(s.memory().tables, reserved);
    let mut s = Store::new();
    s.reserve_exprs(usize::MAX);
    assert_eq!(s.memory().tables, before);
    let mut s = Store::new();
    s.set_max_bytes(s.memory().total() + 4096);
    s.reserve_exprs(1 << 20);
    assert_eq!(s.memory().tables, before);
    let mut first = want[..10].to_vec();
    first.extend_from_slice(&want[3000..3009]);
    assert_eq!(build(&mut s, 10), first);
}

/// A worker store that reads the frozen nodes of a main store (spec perf/13.2).
struct On<'a>(&'a Store);

impl rulean_store::Base for On<'_> {
    fn shared(&self) -> bool {
        true
    }
    fn base_node(&self, k: Kind, i: usize) -> Expr {
        self.0.frozen_node(k, i)
    }
    fn base_side(&self, k: usize, i: usize) -> rulean_store::Side {
        self.0.frozen_side(k, i)
    }
    fn base_find(
        &self,
        node: Expr,
        h: u32,
        stats: &mut rulean_store::ProbeStats,
    ) -> (bool, rulean_store::Raw) {
        self.0.frozen_find(node, h, stats)
    }
    fn base_counts(&self) -> [usize; rulean_store::ids::KIND_COUNT] {
        self.0.frozen_counts()
    }
}

#[test]
fn a_store_on_a_base_shares_the_frozen_nodes() {
    let mut main = Store::new();
    let nat = name(&mut main, "Nat");
    let empty = main.level_list_empty();
    let c = main.mk_const(nat, empty);
    let b0 = main.mk_bvar(0);
    let a = main.mk_app(c, b0);
    let base_apps = main.expr_count(Kind::App);
    let mut w = Store::with_base(On(&main), main.without_exprs());
    // A node of the base has the same handle in the worker.
    assert_eq!(w.mk_bvar(0), b0);
    assert_eq!(w.mk_app(c, b0), a);
    assert_eq!(w.node(a), main.node(a));
    assert_eq!(w.hash(a), main.hash(a));
    assert_eq!(w.expr_count(Kind::App), base_apps);
    // A new node goes after the nodes of the base, and the worker finds it again.
    let b1 = w.mk_bvar(1);
    let a2 = w.mk_app(a, b1);
    assert_eq!(a2.tier(), Tier::Frozen);
    assert_eq!(a2.index(), base_apps);
    assert_eq!(w.mk_app(a, b1), a2);
    assert_eq!(w.node(a2), Expr::App(a, b1));
    assert_eq!(w.expr_count(Kind::App), base_apps + 1);
    // The names of the base are copied, so a name has the same handle.
    assert_eq!(name(&mut w, "Nat"), nat);
    // A scratch node of the worker does not change the frozen nodes.
    w.set_scratch(true);
    let b2 = w.mk_bvar(2);
    assert_eq!(b2.tier(), Tier::Scratch);
    assert_eq!(w.mk_app(c, b0), a);
    assert_eq!(w.mk_app(a, b1), a2);
}
