//! The theorem tier (spec perf/20.5).
//!
//! A first pass over the export finds the expression lines that only the value of one theorem reaches. The parse skips these lines, so they make no node. The check of the theorem reads them again from the file into the scratch tier, and the store removes them after the check. If the check of a later declaration needs the value of the theorem for an unfold, the checker notes the theorem, and the declaration is checked again after a read of the value into the frozen tier.

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom};
use std::time::Instant;

use rulean_format::{Parser, rlb};
use rulean_store::{ExprId, NameId, Store};

use crate::check::newline;
use crate::stats::{ThmRange, walk_export};

/// The result of the first pass.
#[derive(Debug, Default)]
pub(crate) struct Plan {
    /// One bit for each line of the export, from line 0: the line is an expression line that the parse skips.
    pub skip: Vec<u64>,
    /// The ranges of the theorems, in input order.
    pub thms: Vec<ThmRange>,
    /// The count of the expression lines of the export.
    pub exprs: u64,
    /// The count of the lines that the parse skips.
    pub skipped: u64,
    /// The count of the theorems whose value the parse skips.
    pub lazy: u64,
    /// The time of the first pass in milliseconds.
    pub ms: u64,
}

impl Plan {
    /// True if the parse skips the line `n` (from 0).
    pub fn skips(&self, n: u64) -> bool {
        let w = (n / 64) as usize;
        w < self.skip.len() && (self.skip[w] >> (n % 64)) & 1 == 1
    }
}

/// The first pass over the file `path`. `None` for a binary export or an export whose theorem count does not agree with the walk.
pub(crate) fn mark(path: &str) -> std::io::Result<Option<Plan>> {
    let t0 = Instant::now();
    let f = File::open(path)?;
    let mut r = BufReader::with_capacity(1 << 20, f);
    if rlb::is_binary(r.fill_buf()?) {
        return Ok(None);
    }
    let (c, mut g) = walk_export(&mut r, true)?;
    let mut thms = std::mem::take(&mut g.thms);
    if thms.len() as u64 != c.theorems {
        return Ok(None);
    }
    // The value of a theorem is skipped only if its own line is reached by that value only.
    let mut lazy = 0;
    for (k, t) in thms.iter_mut().enumerate() {
        if t.lazy && g.state_of(t.root) != k as u32 + 2 {
            t.lazy = false;
        }
        if t.lazy {
            lazy += 1;
        }
    }
    let mut skip = vec![0u64; (c.lines / 64 + 1) as usize];
    let mut skipped = 0;
    for (p, &s) in g.states().iter().enumerate() {
        if s >= 2 && thms[(s - 2) as usize].lazy {
            let n = u64::from(g.ord[p]);
            skip[(n / 64) as usize] |= 1 << (n % 64);
            skipped += 1;
        }
    }
    drop(g);
    Ok(Some(Plan {
        skip,
        thms,
        exprs: c.expr_lines,
        skipped,
        lazy,
        ms: t0.elapsed().as_millis() as u64,
    }))
}

/// The state of the theorem tier during the check.
pub(crate) struct Lazy {
    file: File,
    pub plan: Plan,
    parser: Parser,
    buf: Vec<u8>,
    /// The position of each theorem in `plan.thms`, from its name. It is built at the first need.
    names: HashMap<u32, usize>,
    /// The theorems whose value is in the frozen tier.
    loaded: Vec<bool>,
    /// The count of the reads of a theorem value for its own check.
    pub reads: u64,
    /// The count of the reads of a theorem value into the frozen tier for an unfold.
    pub loads: u64,
    /// The count of the declarations that were checked again after a load.
    pub retries: u64,
}

impl Lazy {
    /// The state for the file `path`, with the plan of `mark` and the parser after the parse.
    pub fn new(path: &str, plan: Plan, parser: Parser) -> std::io::Result<Lazy> {
        let n = plan.thms.len();
        Ok(Lazy {
            file: File::open(path)?,
            plan,
            parser,
            buf: Vec::new(),
            names: HashMap::new(),
            loaded: vec![false; n],
            reads: 0,
            loads: 0,
            retries: 0,
        })
    }

    /// Reads the skipped lines of theorem `k` into the current tier of the store. The result is the value of the theorem.
    pub fn read(&mut self, store: &mut Store, k: usize) -> Result<ExprId, String> {
        let t = self.plan.thms[k];
        let len = usize::try_from(t.end - t.start).map_err(|_| "a theorem range is too large")?;
        self.buf.resize(len, 0);
        self.file
            .seek(SeekFrom::Start(t.start))
            .and_then(|_| self.file.read_exact(&mut self.buf))
            .map_err(|e| format!("cannot read the export again: {e}"))?;
        let mut n = t.line0;
        let mut s = 0;
        while s < len {
            let e = newline(&self.buf[s..]).map_or(len, |p| s + p);
            if self.plan.skips(n) {
                self.parser
                    .reload_line(store, &self.buf[s..e])
                    .map_err(|e| {
                        format!("cannot read the export again: line {}: {:?}", n + 1, e.kind)
                    })?;
            }
            n += 1;
            s = e + 1;
        }
        self.parser
            .expr_handle(t.root)
            .ok_or_else(|| "the value of a theorem is not in the export".to_owned())
    }

    /// Reads the value of the theorem `name` into the frozen tier, once. The result is the value, or `None` if the theorem is not lazy or is already read.
    pub fn load(
        &mut self,
        store: &mut Store,
        ds: &[rulean_format::Decl],
        name: NameId,
    ) -> Result<Option<ExprId>, String> {
        if self.names.is_empty() {
            let mut k = 0;
            for d in ds {
                if let rulean_format::Decl::Thm(t) = d {
                    self.names.insert(t.name.0, k);
                    k += 1;
                }
            }
        }
        let Some(&k) = self.names.get(&name.0) else {
            return Ok(None);
        };
        if self.loaded[k] || !self.plan.thms[k].lazy {
            return Ok(None);
        }
        let saved = store.uses_scratch();
        store.set_scratch(false);
        let r = self.read(store, k);
        store.set_scratch(saved);
        let v = r?;
        self.loaded[k] = true;
        self.loads += 1;
        Ok(Some(v))
    }
}
