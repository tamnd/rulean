//! The skip and the second read of an expression line for the theorem tier (spec perf/20.5).

use rulean_format::ndjson::expr_index;
use rulean_format::{Decl, Stream};
use rulean_store::Store;
use rulean_store::ids::LAZY;

const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.36.0"}}}"#;

#[test]
fn expr_index_reads_the_key_at_each_position() {
    let cases: &[(&str, Option<u64>)] = &[
        (r#"{"ie":0,"sort":0}"#, Some(0)),
        (r#"{"bvar":0,"ie":2}"#, Some(2)),
        (r#"{"app":{"arg":2,"fn":3},"ie":5}"#, Some(5)),
        (
            r#"{"ie":7,"lam":{"binderInfo":"implicit","body":2,"name":1,"type":0}}"#,
            Some(7),
        ),
        (
            r#"{"app":{"arg":2,"fn":3},"ie":123456789}"#,
            Some(123456789),
        ),
        (r#"{ "app": {"arg":2,"fn":3}, "ie" : 9 , "x":1}"#, Some(9)),
        (r#"{"app":{"arg":2,"ie":3},"x":1}"#, None),
        (r#"{"app":{"arg":2,"fn":3,"ie":4}}"#, None),
        (r#"{"in":1,"str":{"pre":0,"str":"ie"}}"#, None),
        (r#"{"str":"a,\"ie\":5}"}"#, None),
        (r#"{"ie":-1,"sort":0}"#, None),
        ("", None),
    ];
    for (line, want) in cases {
        assert_eq!(expr_index(line.as_bytes()), *want, "{line}");
    }
}

/// An export with a theorem whose value is the line of index 2 (line 8), which the parse skips.
fn export() -> Vec<String> {
    vec![
        META.to_owned(),
        r#"{"in":1,"str":{"pre":0,"str":"A"}}"#.to_owned(),
        r#"{"in":2,"str":{"pre":0,"str":"h"}}"#.to_owned(),
        r#"{"in":3,"str":{"pre":0,"str":"t"}}"#.to_owned(),
        r#"{"ie":0,"sort":0}"#.to_owned(),
        r#"{"const":{"name":1,"us":[]},"ie":1}"#.to_owned(),
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.to_owned(),
        r#"{"axiom":{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}"#.to_owned(),
        r#"{"const":{"name":2,"us":[]},"ie":2}"#.to_owned(),
        r#"{"thm":{"all":[3],"levelParams":[],"name":3,"type":1,"value":2}}"#.to_owned(),
    ]
}

#[test]
fn a_skipped_line_is_read_again_into_the_same_node() {
    let lines = export();
    let mut plain = Store::new();
    let mut s = Stream::new();
    for l in &lines {
        s.line(&mut plain, l.as_bytes());
    }
    let (r, p) = s.end_keep(false);
    let want = match &r.expect("parse").decls[2] {
        Decl::Thm(t) => t.value,
        d => panic!("not a theorem: {d:?}"),
    };
    assert_eq!(p.expr_handle(2), Some(want));

    let mut store = Store::new();
    let mut s = Stream::new();
    for (n, l) in lines.iter().enumerate() {
        if n == 8 {
            s.skip(&mut store, l.as_bytes());
        } else {
            s.line(&mut store, l.as_bytes());
        }
    }
    let (r, mut p) = s.end_keep(false);
    match &r.expect("parse with a skip").decls[2] {
        Decl::Thm(t) => assert_eq!(t.value, LAZY),
        d => panic!("not a theorem: {d:?}"),
    }
    p.reload_line(&mut store, lines[8].as_bytes())
        .expect("second read");
    let v = p.expr_handle(2).expect("a node");
    assert_ne!(v, LAZY);
    assert_eq!(store.node(v), plain.node(want));
}

#[test]
fn a_reference_to_a_skipped_line_outside_a_theorem_value_is_an_error() {
    let mut lines = export();
    // A later declaration refers to the line of index 2 too.
    lines.insert(9, r#"{"def":{"all":[3],"hints":"opaque","levelParams":[],"name":3,"safety":"safe","type":0,"value":2}}"#.to_owned());
    let mut store = Store::new();
    let mut s = Stream::new();
    for (n, l) in lines.iter().enumerate() {
        if n == 8 {
            s.skip(&mut store, l.as_bytes());
        } else {
            s.line(&mut store, l.as_bytes());
        }
    }
    let e = s.end(false).expect_err("a parse error");
    assert_eq!(e.kind, rulean_format::ErrorKind::UndefinedIndex);
}
