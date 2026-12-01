//! The result of `rulean check` and its two output forms: one line of text and the JSON report of spec 09.4.
//!
//! The JSON text is written by hand, so the CLI has no JSON dependency. The schema is in `docs/report.schema.json`. Fields are only added, and a change of a field changes the schema version.

use rulean_core::conv::{Engine, FStats};
use rulean_core::session::SessionStats;
use rulean_core::veval::VStats;

use crate::exit::Code;

/// The schema version of the report.
pub const SCHEMA: &str = "rulean-report/1";

/// The facts of one `check` run.
#[derive(Debug, Default)]
pub struct Report {
    pub code: Code,
    pub input_path: String,
    pub sha256: String,
    pub format_version: String,
    pub lean_version: String,
    pub profile: Option<&'static str>,
    pub declarations: usize,
    pub accepted: usize,
    pub rejected: usize,
    pub failed_decl: Option<String>,
    pub error: Option<String>,
    pub quarantine: Vec<String>,
    /// The axioms that the accepted theorems use, sorted by name (spec 09.4).
    pub axioms_used: Vec<String>,
    pub pin_mismatch: Vec<String>,
    pub deviations: Vec<&'static str>,
    pub wall_ms: u128,
    pub engine: Engine,
    pub confirm_all: bool,
    pub f_stats: FStats,
    /// The counts of engine V (`--engine V`).
    pub v_stats: VStats,
    /// True if the session was on (spec 08.4).
    pub session: bool,
    /// The counts of the session.
    pub s_stats: SessionStats,
    /// The entries in the session at the end.
    pub s_entries: usize,
    /// The slowest declarations of a sequential run, with the time of each in microseconds, the slowest first (at most `SLOWEST`).
    pub slowest: Vec<(String, u64)>,
    /// The work count of the check: the calls of `enter` of the type checker, and the work count of engine V (`VStats::work`) (spec 08.7.4). With `--threads`, this is the sum over the workers, and it can change from one run to the next.
    pub steps: u64,
    /// The calls of `intern_expr` of the store, with the parse. With `--threads`, this is the sum over the stores of the workers.
    pub interns: u64,
    /// The counts of the walks of the expression tables of the store, with the parse (spec perf/05.5). With `--threads`, this is the sum over the stores.
    pub probes: rulean_store::ProbeStats,
    /// The memory of the main checker at the end of the run.
    pub memory: MemoryReport,
    /// The counts of the theorem tier, if the run used it (spec perf/20.5).
    pub tier: Option<TierReport>,
}

/// The counts of the theorem tier (spec perf/20.5).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TierReport {
    /// The expression lines that the parse skipped.
    pub skipped: u64,
    /// The theorems whose value the parse skipped.
    pub theorems: u64,
    /// The reads of a theorem value for the check of the theorem.
    pub reads: u64,
    /// The reads of a theorem value into the frozen tier for an unfold.
    pub loads: u64,
    /// The checks of a declaration again after a load.
    pub retries: u64,
    /// The time of the first pass in milliseconds.
    pub mark_ms: u64,
}

/// The memory of the main checker at the end of a run, in bytes. All values are estimates from the capacities of the arrays (spec 05.11.1), so they can be more than the resident memory.
#[derive(Clone, Copy, Debug, Default)]
pub struct MemoryReport {
    /// The budget of `--max-memory`, or `usize::MAX` if there is no budget.
    pub budget: usize,
    /// The estimate of `Checker::memory`, with the store.
    pub checker: usize,
    /// The parts of the store.
    pub exprs: usize,
    pub names: usize,
    pub strings: usize,
    pub levels: usize,
    pub nats: usize,
    pub tables: usize,
    /// The scratch tier, which is also in `exprs` and `tables`.
    pub scratch: usize,
    /// The memory of the decoded declarations of the input.
    pub others: usize,
    /// The bytes of the growth that made the store full (see `Store::full_need`).
    pub full_need: usize,
    /// The number of frozen nodes of each kind, in the order of `Kind` (spec perf/17).
    pub frozen_nodes: [usize; rulean_store::KIND_COUNT],
    /// The frozen nodes before the check of the first declaration: the nodes of the parse.
    pub frozen_parse: usize,
    /// The frozen nodes that the checks of the declarations add, for each kind of declaration in the order of `GROWTH_KINDS`. A sequential run only (spec perf/20).
    pub frozen_growth: [usize; GROWTH_KINDS.len()],
}

/// The kinds of declaration of `MemoryReport::frozen_growth`.
pub const GROWTH_KINDS: [&str; 7] = ["axiom", "defn", "thm", "opaque", "quot", "induct", "mutual"];

/// The number of declarations in `slowest`.
pub const SLOWEST: usize = 10;

/// The one line of text for standard output.
pub fn text(r: &Report) -> String {
    let w = r.code.word();
    let p = &r.input_path;
    let mut s = match &r.error {
        Some(e) => format!("{w}: {p}: {e}"),
        None => format!(
            "{w}: {p}: {} declarations, {} in quarantine, {} ms",
            r.accepted,
            r.quarantine.len(),
            r.wall_ms
        ),
    };
    if !r.pin_mismatch.is_empty() {
        s.push_str(&format!("\npin mismatch: {}", r.pin_mismatch.join(", ")));
    }
    s
}

/// The JSON report.
pub fn json(r: &Report) -> String {
    let mut s = String::new();
    s.push_str("{\n");
    s.push_str(&format!("  \"schema\": {},\n", quote(SCHEMA)));
    s.push_str(&format!(
        "  \"tool\": {{ \"rulean\": {}, \"build\": \"unverified\" }},\n",
        quote(env!("CARGO_PKG_VERSION"))
    ));
    let format = if r.format_version.is_empty() {
        "ndjson".to_owned()
    } else if r.format_version.starts_with("rlb-") || r.format_version.starts_with("olean-") {
        r.format_version.clone()
    } else {
        format!("ndjson-{}", r.format_version)
    };
    s.push_str(&format!(
        "  \"input\": {{ \"path\": {}, \"format\": {}, \"sha256\": {}, \"lean_version\": {}, \"profile\": {} }},\n",
        quote(&r.input_path),
        quote(&format),
        quote(&r.sha256),
        quote(&r.lean_version),
        match r.profile {
            Some(p) => quote(p),
            None => "null".to_owned(),
        }
    ));
    s.push_str(&format!("  \"verdict\": {},\n", quote(r.code.word())));
    s.push_str(&format!("  \"exit_code\": {},\n", r.code.value()));
    s.push_str(&format!(
        "  \"error\": {},\n",
        match &r.error {
            Some(e) => quote(e),
            None => "null".to_owned(),
        }
    ));
    s.push_str(&format!(
        "  \"failed_decl\": {},\n",
        match &r.failed_decl {
            Some(e) => quote(e),
            None => "null".to_owned(),
        }
    ));
    s.push_str(&format!(
        "  \"summary\": {{ \"declarations\": {}, \"accepted\": {}, \"rejected\": {}, \"quarantine\": {}, \"axioms_used\": {}, \"deviations\": {}, \"wall_ms\": {}, \"steps\": {}, \"interns\": {} }},\n",
        r.declarations,
        r.accepted,
        r.rejected,
        r.quarantine.len(),
        list(&r.axioms_used),
        list(&r.deviations),
        r.wall_ms,
        r.steps,
        r.interns
    ));
    let p = &r.probes;
    s.push_str(&format!(
        "  \"probes\": {{ \"walks\": {}, \"slots\": {}, \"compares\": {}, \"hits\": {} }},\n",
        p.walks, p.slots, p.compares, p.hits
    ));
    s.push_str(&format!("  \"quarantine\": {},\n", list(&r.quarantine)));
    s.push_str(&format!("  \"pin_mismatch\": {},\n", list(&r.pin_mismatch)));
    let f = &r.f_stats;
    s.push_str(&format!(
        "  \"engine\": {{ \"engine\": {}, \"confirm\": {}, \"f_queries\": {}, \"f_equal\": {}, \"f_fallback\": {}, \"f_faults\": {}, \"f_over\": {}, \"r_over\": {}, \"r_confirmed\": {}, \"r_disagree\": {}, \"r_confirm_irrel\": {}, \"r_confirm_rec\": {}, \"r_confirm_eta\": {}, \"f_infer\": {}, \"f_infer_ok\": {} }},\n",
        quote(match r.engine {
            Engine::F => "F",
            Engine::R => "R",
        }),
        quote(if r.confirm_all { "all" } else { "default" }),
        f.queries,
        f.equal,
        f.fallback,
        f.faults,
        f.f_over,
        f.r_over,
        f.confirmed,
        f.disagree,
        f.c_irrel,
        f.c_rec,
        f.c_eta,
        f.infer,
        f.infer_ok
    ));
    let v = &r.v_stats;
    s.push_str(&format!(
        "  \"engine_v\": {{ \"accepted\": {}, \"declined\": {}, \"disagree\": {}, \"evals\": {}, \"eval_hits\": {}, \"infers\": {}, \"infer_hits\": {}, \"eqs\": {}, \"eq_hits\": {}, \"resets\": {}, \"unfolds\": {}, \"fuel_stops\": {}, \"try_stops\": {}, \"rules\": {}, \"fires\": {}, \"work_hi\": {} }},\n",
        v.accepted, v.declined, v.disagree, v.evals, v.eval_hits, v.infers, v.infer_hits, v.eqs, v.eq_hits, v.resets, v.unfolds, v.fuel_stops, v.try_stops, v.rules, v.fires, v.work_hi
    ));
    let t = &r.s_stats;
    s.push_str(&format!(
        "  \"session\": {{ \"on\": {}, \"entries\": {}, \"hits\": {}, \"stores\": {}, \"drops\": {}, \"evictions\": {}, \"promoted\": {} }},\n",
        r.session, r.s_entries, t.hits, t.stores, t.drops, t.evictions, t.promoted
    ));
    let m = &r.memory;
    s.push_str(&format!(
        "  \"memory\": {{ \"budget\": {}, \"checker\": {}, \"exprs\": {}, \"names\": {}, \"strings\": {}, \"levels\": {}, \"nats\": {}, \"tables\": {}, \"scratch\": {}, \"others\": {}, \"full_need\": {}, \"frozen_nodes\": [{}], \"frozen_parse\": {}, \"frozen_growth\": {{ {} }} }},\n",
        if m.budget == usize::MAX { "null".to_owned() } else { m.budget.to_string() },
        m.checker,
        m.exprs,
        m.names,
        m.strings,
        m.levels,
        m.nats,
        m.tables,
        m.scratch,
        m.others,
        m.full_need,
        m.frozen_nodes
            .iter()
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(", "),
        m.frozen_parse,
        GROWTH_KINDS
            .iter()
            .zip(m.frozen_growth.iter())
            .map(|(k, n)| format!("\"{k}\": {n}"))
            .collect::<Vec<_>>()
            .join(", ")
    ));
    match &r.tier {
        Some(t) => s.push_str(&format!(
            "  \"theorem_tier\": {{ \"skipped\": {}, \"theorems\": {}, \"reads\": {}, \"loads\": {}, \"retries\": {}, \"mark_ms\": {} }},\n",
            t.skipped, t.theorems, t.reads, t.loads, t.retries, t.mark_ms
        )),
        None => s.push_str("  \"theorem_tier\": null,\n"),
    }
    s.push_str("  \"slowest\": [");
    for (i, (n, us)) in r.slowest.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&format!("{{ \"name\": {}, \"us\": {us} }}", quote(n)));
    }
    s.push_str("]\n");
    s.push('}');
    s
}

/// A JSON array of strings.
fn list<T: AsRef<str>>(xs: &[T]) -> String {
    let mut s = String::from("[");
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&quote(x.as_ref()));
    }
    s.push(']');
    s
}

/// A JSON string with the escapes of RFC 8259.
pub fn quote(t: &str) -> String {
    let mut s = String::with_capacity(t.len() + 2);
    s.push('"');
    for c in t.chars() {
        match c {
            '"' => s.push_str("\\\""),
            '\\' => s.push_str("\\\\"),
            '\n' => s.push_str("\\n"),
            '\r' => s.push_str("\\r"),
            '\t' => s.push_str("\\t"),
            c if (c as u32) < 0x20 => s.push_str(&format!("\\u{:04x}", c as u32)),
            c => s.push(c),
        }
    }
    s.push('"');
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quote_escapes() {
        assert_eq!(quote("a\"b\\c\nd\u{1}"), "\"a\\\"b\\\\c\\nd\\u0001\"");
    }

    #[test]
    fn json_has_the_fields_of_the_schema() {
        let r = Report {
            code: Code::Reject,
            input_path: "x.ndjson".to_owned(),
            profile: Some("v4.35"),
            error: Some("B: TypeExpected".to_owned()),
            quarantine: vec!["U".to_owned()],
            deviations: vec!["D1"],
            ..Report::default()
        };
        let j = json(&r);
        for f in [
            "\"schema\": \"rulean-report/1\"",
            "\"verdict\": \"reject\"",
            "\"exit_code\": 1",
            "\"profile\": \"v4.35\"",
            "\"quarantine\": [\"U\"]",
            "\"deviations\": [\"D1\"]",
            "\"failed_decl\": null",
            "\"frozen_growth\": { \"axiom\": 0, \"defn\": 0",
        ] {
            assert!(j.contains(f), "{f} is not in {j}");
        }
    }

    #[test]
    fn text_names_the_verdict() {
        let r = Report {
            code: Code::Accept,
            input_path: "x".to_owned(),
            accepted: 3,
            ..Report::default()
        };
        assert_eq!(text(&r), "accept: x: 3 declarations, 0 in quarantine, 0 ms");
    }
}
