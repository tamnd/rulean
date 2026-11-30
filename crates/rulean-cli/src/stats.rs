//! The `stats` command (spec perf/20.4).
//!
//! The command reads an NDJSON export with one pass and writes the measures that the memory design of spec perf/20.5 needs. It does not check the declarations, and it does not make store nodes. It keeps the child lines of each expression line and one state for each line, so its memory is about 16 bytes for each expression line.
//!
//! The state of a line tells which roots reach it. A root is an expression of a declaration line. The value of a theorem is a theorem root, and each other expression of a declaration (a type, the value of a definition, a rule) is a shared root. A line that only the value of one theorem reaches gets the number of that theorem. A line that a shared root or the values of two theorems reach is shared. The state of a line changes at most two times (free, then one theorem, then shared), so the walks read each child edge at most two times.
//!
//! With `--parse`, the command then parses the export again into a store, as `check --parse-only` does, and writes the count of the interns that find an equal node in the table. This parse needs the memory of the full store.

use std::io::BufRead;
use std::time::Instant;

use rulean_format::rlb;
use rulean_store::Store;

use crate::check::{error_text, expr_hint, open_input, read_export};
use crate::exit::Code;

/// The state of a line that no root reaches.
const FREE: u32 = 0;
/// The state of a line that a shared root, or the values of two theorems, reach. A line with the state `k + 1` is reached only by the value of theorem `k`, where the first theorem is 1.
pub(crate) const SHARED: u32 = 1;
/// The value of an index that has no line.
const NONE: u32 = u32::MAX;

/// The options of `stats`.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Options {
    /// The input file.
    pub input: Option<String>,
    /// Parse the export again into a store, for the count of the interns that find a node.
    pub parse: bool,
}

/// Reads the options of `stats`.
pub fn options(args: &[String]) -> Result<Options, String> {
    let mut o = Options::default();
    for a in args {
        if a == "--parse" {
            o.parse = true;
        } else if a.starts_with('-') && a != "-" {
            return Err(format!("unknown option `{a}`"));
        } else if o.input.is_none() {
            o.input = Some(a.clone());
        } else {
            return Err(format!("more than one input: `{a}`"));
        }
    }
    if o.input.is_none() {
        return Err("no input".to_owned());
    }
    Ok(o)
}

/// Runs `stats` with the arguments after the command name.
pub fn run(args: &[String]) -> Code {
    let o = match options(args) {
        Ok(o) => o,
        Err(e) => {
            eprintln!("rulean stats: {e}");
            return Code::Usage;
        }
    };
    let path = o.input.clone().unwrap_or_default();
    let input = match open_input(&path) {
        Ok(i) => i,
        Err(e) => {
            eprintln!("rulean: cannot read {path}: {e}");
            return Code::Input;
        }
    };
    let start = Instant::now();
    let mut reader = input.reader;
    let counts = match measure(&mut reader) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("rulean: cannot read {path}: {e}");
            return Code::Input;
        }
    };
    println!("stats {path}: {} ms", start.elapsed().as_millis());
    print!("{}", counts.text());
    if !o.parse {
        return Code::Accept;
    }
    parse_again(&path, &counts)
}

/// The `--parse` part: parses the export into a store and writes the intern counts.
fn parse_again(path: &str, counts: &Counts) -> Code {
    let input = match open_input(path) {
        Ok(i) => i,
        Err(e) => {
            eprintln!("rulean: cannot read {path}: {e}");
            return Code::Input;
        }
    };
    let start = Instant::now();
    let mut store = Store::new();
    store.reserve_exprs(expr_hint(&input.source));
    let parsed = match read_export(&mut store, input.reader) {
        Ok((p, _)) => p,
        Err(e) => {
            eprintln!("rulean: cannot read {path}: {e}");
            return Code::Input;
        }
    };
    if let Err(e) = parsed {
        eprintln!("rulean: {path}: {}", error_text(&e));
        return Code::Input;
    }
    let p = store.probe_stats();
    println!("parse: {} ms", start.elapsed().as_millis());
    println!("store expression nodes: {}", store.expr_total());
    println!("store bytes: {}", store.memory().total());
    println!(
        "table walks: {}, walks that find an equal node: {} ({})",
        p.walks,
        p.hits,
        share(p.hits, p.walks)
    );
    println!(
        "expression lines that give no new node: {}",
        counts.expr_lines.saturating_sub(store.expr_total() as u64)
    );
    Code::Accept
}

/// The measures of one export.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// All lines.
    pub lines: u64,
    /// The bytes of all lines, with the newlines.
    pub bytes: u64,
    /// The expression lines.
    pub expr_lines: u64,
    /// The bytes of the expression lines.
    pub expr_bytes: u64,
    /// The largest index of an expression line.
    pub max_index: u64,
    /// The declaration lines.
    pub decls: u64,
    /// The theorem lines.
    pub theorems: u64,
    /// The child references of the expression lines.
    pub edges: u64,
    /// The references to an index that has no line before the reference.
    pub unknown: u64,
    /// The lines that no root reaches.
    pub free: u64,
    /// The lines that are shared at the end.
    pub shared: u64,
    /// The lines that only the value of one theorem reaches at the end.
    pub owned: u64,
    /// The lines that only the value of one theorem reached, and that a later root then reached.
    pub moved: u64,
    /// The lines that a theorem value reached first, and that come before the previous declaration line.
    pub outside: u64,
}

impl Counts {
    /// The text of the measures, one measure on each line.
    pub fn text(&self) -> String {
        let n = self.expr_lines;
        let mut s = String::new();
        s.push_str(&format!("lines: {}, bytes: {}\n", self.lines, self.bytes));
        s.push_str(&format!(
            "expression lines: {} ({} bytes), the largest index: {}\n",
            n, self.expr_bytes, self.max_index
        ));
        s.push_str(&format!(
            "declarations: {}, theorems: {}\n",
            self.decls, self.theorems
        ));
        s.push_str(&format!(
            "child references: {}, references to no line: {}\n",
            self.edges, self.unknown
        ));
        s.push_str(&format!(
            "lines that no root reaches: {} ({})\n",
            self.free,
            share(self.free, n)
        ));
        s.push_str(&format!(
            "lines that are shared: {} ({})\n",
            self.shared,
            share(self.shared, n)
        ));
        s.push_str(&format!(
            "lines that only the value of one theorem reaches: {} ({})\n",
            self.owned,
            share(self.owned, n)
        ));
        s.push_str(&format!(
            "lines of the value of one theorem that a later root reaches: {} ({} of the lines that a theorem value reached first)\n",
            self.moved,
            share(self.moved, self.moved + self.owned)
        ));
        s.push_str(&format!(
            "lines that a theorem value reached first, before the previous declaration line: {}\n",
            self.outside
        ));
        s
    }
}

/// The text of `a` over `b` in percent, with one decimal.
fn share(a: u64, b: u64) -> String {
    if b == 0 {
        return "0.0%".to_owned();
    }
    let tenths = (a as u128 * 1000 + b as u128 / 2) / b as u128;
    format!("{}.{}%", tenths / 10, tenths % 10)
}

/// The key of a value in a line. Only the keys with an expression index are named.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Key {
    /// `ie`: the index of an expression line.
    Ie,
    /// A child of an expression: `fn`, `arg`, `body`, `expr` or `struct`.
    Child,
    /// `type`: a child of a binder expression, or a root of a declaration.
    Type,
    /// `value`: a child of a `letE`, or a root of a declaration.
    Value,
    /// `rhs`: a root of a recursor rule.
    Rhs,
    /// Another key.
    Other,
}

fn key_of(k: &[u8]) -> Key {
    match k {
        b"ie" => Key::Ie,
        b"fn" | b"arg" | b"body" | b"expr" | b"struct" => Key::Child,
        b"type" => Key::Type,
        b"value" => Key::Value,
        b"rhs" => Key::Rhs,
        _ => Key::Other,
    }
}

/// The kind of a line, from its first-level keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Top {
    /// Not an expression line and not a declaration line.
    None,
    /// An expression line.
    Expr,
    /// A theorem line.
    Thm,
    /// Another declaration line.
    Decl,
}

fn top_of(k: &[u8], old: Top) -> Top {
    match k {
        b"ie" => Top::Expr,
        b"thm" => Top::Thm,
        b"def" | b"opaque" | b"axiom" | b"quot" | b"inductive" => Top::Decl,
        _ => old,
    }
}

/// A key with an integer value: the key, the object depth of the key and the value.
type Num = (Key, u32, u64);

/// Reads the keys of one line that have an integer value. The value of a `data` key (the metadata of an `mdata` line) is not read. The result is the kind of the line.
fn scan(b: &[u8], nums: &mut Vec<Num>) -> Top {
    nums.clear();
    let mut top = Top::None;
    let mut depth: u32 = 0;
    let mut key = Key::Other;
    let mut key_depth: u32 = 0;
    let mut after_colon = false;
    // The depth of a `data` key whose value the scan skips.
    let mut skip: Option<u32> = None;
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if c == b'"' {
            let s = i + 1;
            let mut j = s;
            while j < b.len() && b[j] != b'"' {
                if b[j] == b'\\' {
                    j += 1;
                }
                j += 1;
            }
            let text = &b[s..j.min(b.len())];
            i = j + 1;
            let mut k = i;
            while k < b.len() && b[k].is_ascii_whitespace() {
                k += 1;
            }
            after_colon = false;
            if k < b.len() && b[k] == b':' && skip.is_none() {
                key = key_of(text);
                key_depth = depth;
                if depth == 1 {
                    top = top_of(text, top);
                }
                if text == b"data" {
                    skip = Some(depth);
                }
                after_colon = true;
                i = k + 1;
            }
            continue;
        }
        if c.is_ascii_digit() && after_colon && skip.is_none() {
            let mut v: u64 = 0;
            while i < b.len() && b[i].is_ascii_digit() {
                v = v.saturating_mul(10).saturating_add(u64::from(b[i] - b'0'));
                i += 1;
            }
            nums.push((key, key_depth, v));
            after_colon = false;
            continue;
        }
        if !c.is_ascii_whitespace() {
            after_colon = false;
        }
        if c == b'{' || c == b'[' {
            depth += 1;
        } else if c == b'}' || c == b']' {
            depth = depth.saturating_sub(1);
            if skip.is_some_and(|d| depth < d) {
                skip = None;
            }
        } else if c == b',' && skip == Some(depth) {
            skip = None;
        }
        i += 1;
    }
    top
}

/// The lines of the value of one theorem in the export (spec perf/20.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ThmRange {
    /// The expression index of the value.
    pub root: u64,
    /// True if the lines that only this value reaches are all in the range, so the parse can skip them.
    pub lazy: bool,
    /// The byte offset of the line after the previous declaration line.
    pub start: u64,
    /// The line number (from 0) of the line at `start`.
    pub line0: u64,
    /// The byte offset of the theorem line.
    pub end: u64,
}

/// The child lines of each expression line and the state of each line.
#[derive(Debug)]
pub(crate) struct Graph {
    /// The line number of each index, or `NONE`. The line number of an expression line is its position among the expression lines.
    line: Vec<u32>,
    /// The position of the first child of each line in `kids`, with one more entry at the end.
    start: Vec<u32>,
    /// The child lines.
    kids: Vec<u32>,
    /// The state of each line.
    state: Vec<u32>,
    /// The work stack of a walk: a line and the state that the walk gives.
    stack: Vec<(u32, u32)>,
    /// The count of the expression lines at the previous declaration line.
    range_start: u32,
    /// The line number (from 0) of each expression line, if `record` is true.
    pub ord: Vec<u32>,
    /// The ranges of the theorems in input order, if `record` is true.
    pub thms: Vec<ThmRange>,
    /// Keep `ord` and `thms`.
    record: bool,
    /// The byte offset and the line number of the current line.
    pub at: (u64, u64),
    /// The byte offset and the line number of the line after the previous declaration line.
    after_decl: (u64, u64),
}

impl Graph {
    fn new() -> Graph {
        Graph {
            line: Vec::new(),
            start: vec![0],
            kids: Vec::new(),
            state: Vec::new(),
            stack: Vec::new(),
            range_start: 0,
            ord: Vec::new(),
            thms: Vec::new(),
            record: false,
            at: (0, 0),
            after_decl: (0, 0),
        }
    }

    /// The state of the line of the expression index `index`, or `FREE` if the index has no line.
    pub fn state_of(&self, index: u64) -> u32 {
        let l = self.lookup(index);
        if l == NONE {
            FREE
        } else {
            self.state[l as usize]
        }
    }

    /// The final state of each expression line, in line order.
    pub fn states(&self) -> &[u32] {
        &self.state
    }

    fn lookup(&self, index: u64) -> u32 {
        usize::try_from(index)
            .ok()
            .and_then(|i| self.line.get(i).copied())
            .unwrap_or(NONE)
    }

    /// Adds an expression line with the index `ie` and the child references of `nums`.
    fn add_expr(&mut self, nums: &[Num], c: &mut Counts) -> std::io::Result<()> {
        let mut ie = None;
        for &(k, d, v) in nums {
            if k == Key::Ie && d == 1 {
                ie = Some(v);
            } else if d == 2 && matches!(k, Key::Child | Key::Type | Key::Value) {
                c.edges += 1;
                let l = self.lookup(v);
                if l == NONE {
                    c.unknown += 1;
                } else {
                    self.kids.push(l);
                }
            }
        }
        let Some(ie) = ie else {
            return Ok(());
        };
        let too_large = || std::io::Error::other("the export is too large for stats");
        let id = u32::try_from(self.state.len()).map_err(|_| too_large())?;
        let end = u32::try_from(self.kids.len()).map_err(|_| too_large())?;
        if id == NONE || ie >= u64::from(NONE) {
            return Err(too_large());
        }
        let i = ie as usize;
        if i >= self.line.len() {
            self.line.resize(i + 1, NONE);
        }
        self.line[i] = id;
        self.start.push(end);
        self.state.push(FREE);
        if self.record {
            self.ord
                .push(u32::try_from(self.at.1).map_err(|_| too_large())?);
        }
        c.expr_lines += 1;
        c.max_index = c.max_index.max(ie);
        Ok(())
    }

    /// Adds a declaration line: the walks from its roots. The shared roots go first, so that the lines of the type of a theorem are shared before the walk of its value.
    fn add_decl(&mut self, top: Top, nums: &[Num], c: &mut Counts) {
        c.decls += 1;
        let mut tag = SHARED;
        if top == Top::Thm {
            c.theorems += 1;
            tag = u32::try_from(c.theorems + 1).unwrap_or(NONE - 1);
        }
        for &(k, d, v) in nums {
            let thm_value = top == Top::Thm && k == Key::Value && d == 2;
            if matches!(k, Key::Type | Key::Value | Key::Rhs) && !thm_value {
                self.walk(v, SHARED, c);
            }
        }
        for &(k, d, v) in nums {
            if top == Top::Thm && k == Key::Value && d == 2 {
                if self.record {
                    self.thms.push(ThmRange {
                        root: v,
                        lazy: true,
                        start: self.after_decl.0,
                        line0: self.after_decl.1,
                        end: self.at.0,
                    });
                }
                self.walk(v, tag, c);
            }
        }
        self.range_start = u32::try_from(self.state.len()).unwrap_or(NONE);
    }

    /// Gives the state `tag` to the lines that the index `root` reaches. A line of another theorem becomes shared, and a shared line stops the walk, because the lines that it reaches are shared too.
    fn walk(&mut self, root: u64, tag: u32, c: &mut Counts) {
        let r = self.lookup(root);
        if r == NONE {
            c.unknown += 1;
            return;
        }
        self.stack.push((r, tag));
        while let Some((n, t)) = self.stack.pop() {
            let ni = n as usize;
            let s = self.state[ni];
            let next = if s == SHARED || s == t {
                continue;
            } else if s == FREE {
                if t != SHARED && n < self.range_start {
                    c.outside += 1;
                    if self.record
                        && t >= 2
                        && let Some(r) = self.thms.get_mut((t - 2) as usize)
                    {
                        r.lazy = false;
                    }
                }
                t
            } else {
                // The line was reached by the value of another theorem only.
                c.moved += 1;
                SHARED
            };
            self.state[ni] = next;
            let (a, b) = (self.start[ni] as usize, self.start[ni + 1] as usize);
            for &kid in &self.kids[a..b] {
                self.stack.push((kid, next));
            }
        }
    }

    /// Adds the final states to the counts.
    fn finish(&self, c: &mut Counts) {
        for &s in &self.state {
            match s {
                FREE => c.free += 1,
                SHARED => c.shared += 1,
                _ => c.owned += 1,
            }
        }
    }
}

/// Reads an NDJSON export and gives its measures. A binary export is an error, because its nodes have no lines.
pub fn measure<R: BufRead>(input: &mut R) -> std::io::Result<Counts> {
    let (c, _) = walk_export(input, false)?;
    Ok(c)
}

/// The pass of `measure`. With `record`, the graph keeps the line number of each expression line and the range of each theorem, for the theorem tier (spec perf/20.5).
pub(crate) fn walk_export<R: BufRead>(
    input: &mut R,
    record: bool,
) -> std::io::Result<(Counts, Graph)> {
    if rlb::is_binary(input.fill_buf()?) {
        return Err(std::io::Error::other(
            "stats reads only an NDJSON export, not the binary format",
        ));
    }
    let mut c = Counts::default();
    let mut g = Graph::new();
    g.record = record;
    let mut buf = Vec::new();
    let mut nums = Vec::new();
    loop {
        buf.clear();
        let n = input.read_until(b'\n', &mut buf)?;
        if n == 0 {
            break;
        }
        g.at = (c.bytes, c.lines);
        c.lines += 1;
        c.bytes += n as u64;
        let top = scan(&buf, &mut nums);
        match top {
            Top::Expr => {
                c.expr_bytes += n as u64;
                g.add_expr(&nums, &mut c)?;
            }
            Top::Thm | Top::Decl => {
                g.add_decl(top, &nums, &mut c);
                g.after_decl = (c.bytes, c.lines);
            }
            Top::None => {}
        }
    }
    g.finish(&mut c);
    Ok((c, g))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn counts(text: &str) -> Counts {
        measure(&mut text.as_bytes()).expect("measure")
    }

    #[test]
    fn the_scan_reads_the_keys_with_an_index() {
        let mut nums = Vec::new();
        let top = scan(
            br#"{"ie":7,"lam":{"binderInfo":"default","body":5,"name":9,"type":6}}"#,
            &mut nums,
        );
        assert_eq!(top, Top::Expr);
        assert_eq!(
            nums,
            vec![
                (Key::Ie, 1, 7),
                (Key::Child, 2, 5),
                (Key::Other, 2, 9),
                (Key::Type, 2, 6)
            ]
        );
    }

    #[test]
    fn the_scan_skips_the_metadata() {
        let mut nums = Vec::new();
        let top = scan(
            br#"{"ie":4,"mdata":{"data":{"k":{"value":3},"type":2},"expr":1}}"#,
            &mut nums,
        );
        assert_eq!(top, Top::Expr);
        assert_eq!(nums, vec![(Key::Ie, 1, 4), (Key::Child, 2, 1)]);
    }

    #[test]
    fn the_scan_finds_the_roots_of_an_inductive() {
        let mut nums = Vec::new();
        let top = scan(
            br#"{"inductive":{"ctors":[{"name":2,"type":1}],"recs":[{"rules":[{"ctor":2,"rhs":18}],"type":15}],"types":[{"all":[1],"type":0}]}}"#,
            &mut nums,
        );
        assert_eq!(top, Top::Decl);
        let roots: Vec<u64> = nums
            .iter()
            .filter(|n| matches!(n.0, Key::Type | Key::Rhs))
            .map(|n| n.2)
            .collect();
        assert_eq!(roots, vec![1, 18, 15, 0]);
    }

    // Lines 0 and 1 are the type. Line 2 is only in the value of theorem A. Line 3 is in the value of A, and the value of theorem B then reaches it. Line 4 is in no declaration.
    const EXPORT: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"ie":0,"sort":0}
{"ie":1,"forallE":{"binderInfo":"default","body":0,"name":0,"type":0}}
{"ie":2,"bvar":0}
{"ie":3,"lam":{"binderInfo":"default","body":2,"name":0,"type":1}}
{"ie":4,"bvar":1}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":1}}
{"ie":5,"app":{"arg":3,"fn":3}}
{"thm":{"all":[2],"levelParams":[],"name":2,"type":1,"value":5}}
{"ie":6,"app":{"arg":3,"fn":0}}
{"thm":{"all":[3],"levelParams":[],"name":3,"type":1,"value":6}}
"#;

    #[test]
    fn the_states_follow_the_roots() {
        let c = counts(EXPORT);
        assert_eq!(c.lines, 11);
        assert_eq!(c.expr_lines, 7);
        assert_eq!(c.max_index, 6);
        assert_eq!(c.decls, 3);
        assert_eq!(c.theorems, 2);
        assert_eq!(c.unknown, 0);
        // Line 4 is free. Lines 0 and 1 are shared from the start, and lines 3 and 2 become shared when the value of B reaches them.
        assert_eq!(c.free, 1);
        assert_eq!(c.shared, 4);
        // Line 5 stays in A, and line 6 stays in B.
        assert_eq!(c.owned, 2);
        assert_eq!(c.moved, 2);
        // Lines 2 and 3 come before the axiom line, and the value of A reached them first.
        assert_eq!(c.outside, 2);
    }

    #[test]
    fn a_reference_to_no_line_is_counted() {
        let c = counts(
            "{\"ie\":1,\"app\":{\"arg\":0,\"fn\":0}}\n{\"thm\":{\"name\":1,\"type\":9,\"value\":1}}\n",
        );
        assert_eq!(c.edges, 2);
        assert_eq!(c.unknown, 3);
        assert_eq!(c.owned, 1);
    }

    #[test]
    fn the_options_need_one_input() {
        assert!(options(&[]).is_err());
        assert!(options(&["--frob".to_owned()]).is_err());
        let o = options(&["x.ndjson".to_owned(), "--parse".to_owned()]).expect("valid");
        assert_eq!(o.input.as_deref(), Some("x.ndjson"));
        assert!(o.parse);
    }

    #[test]
    fn the_share_has_one_decimal() {
        assert_eq!(share(1, 3), "33.3%");
        assert_eq!(share(0, 0), "0.0%");
        assert_eq!(share(5, 5), "100.0%");
    }
}
