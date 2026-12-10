//! The lean4export NDJSON 3.x parser (spec 07.1).
//!
//! The parser reads one line at a time. A name, level or expression record goes into the store, and the parser keeps the handle in the table of its index. A declaration record becomes a `Decl`. The parser builds no tree of the input.

use alloc::vec::Vec;
use rulean_nat::Nat;
use rulean_store::ids::{LAZY, low, raw};
use rulean_store::{BinderInfo, ExprId, LevelId, LevelListId, NameId, Raw, Store};

use crate::decl::{
    Axiom, Ctor, Decl, Defn, Hints, Induct, InductType, Opaque, Quot, QuotKind, Rec, RecRule,
    Safety, Thm,
};
use crate::error::{Error, ErrorKind};
use crate::json::{NONE, Obj, Range, Scanner, at, skip_ws, utf8_valid};
use crate::keys;

mod fast;

/// The newest minor version of format 3 that the parser knows.
pub const KNOWN_MINOR: u64 = 1;

/// The largest index that the parser tables accept. A larger index is a decline (spec 07.1.2 permits gaps, so the table size follows the index, not the line count).
pub const MAX_TABLE_INDEX: u64 = 1 << 28;

/// The largest number of decimal digits of a `natVal`. A value below 2^(2^30), which is 128 MiB, has at most this many digits (spec 05.8).
pub const MAX_NAT_DIGITS: usize = 323_228_497;

/// The largest number of bits of a `natVal`: 128 MiB.
pub const MAX_NAT_BITS: u64 = 1 << 30;

/// The value of an undefined slot of an index table.
const UNDEF: Raw = Raw::MAX;

/// The value of the key `ie` of the outer object of the line `b`: the index of an expression line. `None` if the outer object has no such key with an integer value.
pub fn expr_index(b: &[u8]) -> Option<u64> {
    // The keys of an export line are in order, so the key "ie" is first or last in most lines.
    match index_at_edge(b) {
        Some(v) => Some(v),
        None => index_scan(b),
    }
}

/// The value of the key "ie" if the line starts with `{"ie":` or ends with `,"ie":N}`, else `None`. The last `}` of a line closes the top object, so a key just before it is at depth 1.
fn index_at_edge(b: &[u8]) -> Option<u64> {
    let head: &[u8] = b"{\"ie\":";
    let tail: &[u8] = b",\"ie\":";
    if b.len() > head.len() && &b[..head.len()] == head {
        let mut i = head.len();
        let mut v: u64 = 0;
        while i < b.len() && b[i].is_ascii_digit() && v <= MAX_TABLE_INDEX {
            v = v * 10 + (b[i] - b'0') as u64;
            i += 1;
        }
        let ok =
            i > head.len() && v <= MAX_TABLE_INDEX && i < b.len() && (b[i] == b',' || b[i] == b'}');
        return if ok { Some(v) } else { None };
    }
    if b.is_empty() || b[b.len() - 1] != b'}' {
        return None;
    }
    let e = b.len() - 1;
    let mut i = e;
    while i > 0 && e - i <= 10 && b[i - 1].is_ascii_digit() {
        i -= 1;
    }
    if i == e || e - i > 10 || i < tail.len() || &b[i - tail.len()..i] != tail {
        return None;
    }
    let mut v: u64 = 0;
    let mut k = i;
    while k < e {
        v = v * 10 + (b[k] - b'0') as u64;
        k += 1;
    }
    if v <= MAX_TABLE_INDEX { Some(v) } else { None }
}

/// `expr_index` with a scan of the line from the start.
fn index_scan(b: &[u8]) -> Option<u64> {
    let mut depth: u32 = 0;
    let mut i = 0;
    let mut found: Option<u64> = None;
    let mut done = false;
    while !done && i < b.len() {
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
            let key = depth == 1 && j == s + 2 && j < b.len() && b[s] == b'i' && b[s + 1] == b'e';
            i = skip_ws(b, j + 1);
            if key && i < b.len() && b[i] == b':' {
                i = skip_ws(b, i + 1);
                let d0 = i;
                let mut v: u64 = 0;
                while i < b.len() && b[i].is_ascii_digit() && v <= MAX_TABLE_INDEX {
                    v = v * 10 + (b[i] - b'0') as u64;
                    i += 1;
                }
                if i > d0 && v <= MAX_TABLE_INDEX {
                    found = Some(v);
                }
                done = true;
            }
        } else {
            if c == b'{' || c == b'[' {
                depth += 1;
            } else if (c == b'}' || c == b']') && depth > 0 {
                depth -= 1;
            }
            i += 1;
        }
    }
    found
}

/// A table from the indices of one record kind to store handles.
#[derive(Debug)]
struct Index {
    slots: Vec<Raw>,
}

impl Index {
    fn new() -> Index {
        Index { slots: Vec::new() }
    }

    fn get(&self, k: u64) -> Raw {
        if k < self.slots.len() as u64 {
            self.slots[k as usize]
        } else {
            UNDEF
        }
    }
}

/// The state of the parser between lines.
#[derive(Debug)]
pub struct Parser {
    scan: Scanner,
    names: Index,
    levels: Index,
    exprs: Index,
    line: u64,
    /// The `lean.version` string of the meta line, or empty if the meta line has none.
    lean_version: Vec<u8>,
    /// The `format.version` string of the meta line.
    format_version: Vec<u8>,
    /// True if the parser tries the template fast path first (spec perf/05.3).
    fast: bool,
    /// The number of lines that the fast path read.
    fast_lines: u64,
    /// The levels of a `const` record on the fast path.
    us: Vec<LevelId>,
    /// The end of the last line that the fast path read.
    fast_end: usize,
}

impl Default for Parser {
    fn default() -> Parser {
        Parser::new()
    }
}

/// The record kinds of a line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Record {
    Meta,
    Name,
    Level,
    Expr,
    Decl,
}

impl Parser {
    /// A new parser. Name index 0 is the anonymous name and level index 0 is zero.
    pub fn new() -> Parser {
        let mut p = Parser {
            scan: Scanner::new(),
            names: Index::new(),
            levels: Index::new(),
            exprs: Index::new(),
            line: 0,
            lean_version: Vec::new(),
            format_version: Vec::new(),
            fast: true,
            fast_lines: 0,
            us: Vec::new(),
            fast_end: 0,
        };
        p.names.slots.push(0);
        p.levels.slots.push(0);
        p
    }

    /// The `lean.version` string of the meta line (spec 05.2), or an empty string if the meta line has none.
    pub fn lean_version(&self) -> &[u8] {
        &self.lean_version
    }

    /// The number of lines that the parser has read.
    pub fn lines(&self) -> u64 {
        self.line
    }

    /// Turns the template fast path on or off. It is on by default. The two settings give the same result on each input. The tests use this to compare the fast path with the general parser.
    pub fn set_fast(&mut self, on: bool) {
        self.fast = on;
    }

    /// The number of lines that the template fast path read.
    pub fn fast_lines(&self) -> u64 {
        self.fast_lines
    }

    /// Reads one line, without its newline. The result is the declaration of the line, if the line is a declaration record.
    pub fn line(&mut self, store: &mut Store, b: &[u8]) -> Result<Option<Decl>, Error> {
        self.line += 1;
        self.scan.fault = None;
        // Line 1 must be the meta line, and the fast path has no form for it.
        let d = if self.fast && self.line != 1 && self.fast_line(store, b) {
            None
        } else {
            self.record(store, b)
        };
        self.result(store, d)
    }

    /// The result of the line that the parser read last, which gave `d`.
    fn result(&mut self, store: &Store, d: Option<Decl>) -> Result<Option<Decl>, Error> {
        if store.is_full() {
            self.scan.fail(ErrorKind::StoreFull);
        }
        match self.scan.fault {
            Some(kind) => Err(Error {
                line: self.line,
                kind,
            }),
            None => Ok(d),
        }
    }

    /// Reads the line at the start of `b`, which must have a newline. The line ends at the first newline of `b`. The result is the result of `line` and the end of the line. The fast path finds the end of a line when it reads the line, so a line that it reads is not searched for its newline.
    pub fn line_at(&mut self, store: &mut Store, b: &[u8]) -> (Result<Option<Decl>, Error>, usize) {
        let fast = self.line_start(store, b);
        self.line_end(store, b, fast)
    }

    /// The first part of `line_at`: it counts the line and gives the line to the fast path. The result is true if the fast path read the line. Then the line ends at `fast_end`.
    #[inline(always)]
    fn line_start(&mut self, store: &mut Store, b: &[u8]) -> bool {
        self.line += 1;
        self.scan.fault = None;
        self.fast && self.line != 1 && self.fast_line(store, b)
    }

    /// True if a line that the fast path read gives `Ok(None)` in `result`: the store is not full and the line has no fault. Then `line_end` and `Stream::take` do nothing more (spec perf/05.11).
    #[inline(always)]
    fn fast_done(&self, store: &Store) -> bool {
        !store.is_full() && matches!(self.scan.fault, None)
    }

    /// The second part of `line_at`, after `line_start` gave `fast`.
    fn line_end(
        &mut self,
        store: &mut Store,
        b: &[u8],
        fast: bool,
    ) -> (Result<Option<Decl>, Error>, usize) {
        let end = if fast { self.fast_end } else { newline(b) };
        let d = if fast {
            None
        } else {
            self.record(store, &b[..end])
        };
        (self.result(store, d), end)
    }

    /// Reads an expression line of the value of one theorem without a node (spec perf/20.5). The index of the line gets `LAZY`, and only the value of a theorem can refer to it. `reload_line` reads the line later.
    pub fn skip_line(&mut self, store: &mut Store, b: &[u8]) -> Result<(), Error> {
        self.line += 1;
        self.scan.fault = None;
        match expr_index(b) {
            Some(k) => self.define(store, Record::Expr, k, LAZY.0),
            None => self.fail(ErrorKind::BadJson),
        }
        match self.scan.fault {
            Some(kind) => Err(Error {
                line: self.line,
                kind,
            }),
            None => Ok(()),
        }
    }

    /// Reads again an expression line that `skip_line` read, into the current tier of the store. The index of the line gets the new node. The line count does not change. An error has line 0.
    pub fn reload_line(&mut self, store: &mut Store, b: &[u8]) -> Result<(), Error> {
        let k = match expr_index(b) {
            Some(k) => k,
            None => MAX_TABLE_INDEX + 1,
        };
        let line = self.line;
        // The line is not the meta line.
        self.line = 2;
        let r = if k < self.exprs.slots.len() as u64 {
            self.exprs.slots[k as usize] = UNDEF;
            match self.line(store, b) {
                Ok(_) => Ok(()),
                Err(e) => Err(e),
            }
        } else {
            Err(Error {
                line: 0,
                kind: ErrorKind::UndefinedIndex,
            })
        };
        self.line = line;
        match r {
            Ok(()) => Ok(()),
            Err(e) => Err(Error {
                line: 0,
                kind: e.kind,
            }),
        }
    }

    /// The node of the expression index `k`, or `None` if the index has no node.
    pub fn expr_handle(&self, k: u64) -> Option<ExprId> {
        let v = self.exprs.get(k);
        if v == UNDEF || v == LAZY.0 {
            None
        } else {
            Some(ExprId(v))
        }
    }

    fn ok(&self) -> bool {
        self.scan.ok()
    }

    fn fail(&mut self, kind: ErrorKind) {
        self.scan.fail(kind);
    }

    fn record(&mut self, store: &mut Store, b: &[u8]) -> Option<Decl> {
        // Line 1 must be the meta line, and the fast path has no form for it.
        let d = if self.fast && self.line != 1 {
            self.fast_decl(b)
        } else {
            None
        };
        if matches!(d, Some(_)) {
            d
        } else {
            self.record_json(store, b)
        }
    }

    /// Reads a record with the general JSON scanner.
    fn record_json(&mut self, store: &mut Store, b: &[u8]) -> Option<Decl> {
        if b.len() == 0 {
            self.fail(ErrorKind::EmptyLine);
            return None;
        }
        if !utf8_valid(b) {
            self.fail(ErrorKind::BadUtf8);
            return None;
        }
        let mut o = Obj::empty();
        let end = self.scan.object(b, 0, &mut o);
        if self.ok() && skip_ws(b, end) != b.len() {
            self.fail(ErrorKind::BadJson);
        }
        let kind = self.kind_of(&o);
        if !self.ok() {
            return None;
        }
        if self.line == 1 && kind != Record::Meta {
            self.fail(ErrorKind::NoMeta);
        }
        if self.line != 1 && kind == Record::Meta {
            self.fail(ErrorKind::LateMeta);
        }
        match kind {
            Record::Meta => {
                self.meta(b, &o);
                None
            }
            Record::Name => {
                self.name_record(store, b, &o);
                None
            }
            Record::Level => {
                self.level_record(store, b, &o);
                None
            }
            Record::Expr => {
                self.expr_record(store, b, &o);
                None
            }
            Record::Decl => self.decl_record(b, &o),
        }
    }

    /// The record kind of a line, from its keys.
    fn kind_of(&mut self, o: &Obj) -> Record {
        let decls = count(
            o,
            &[
                keys::AXIOM,
                keys::DEF,
                keys::OPAQUE,
                keys::THM,
                keys::QUOT,
                keys::INDUCTIVE,
            ],
        );
        let tags = count(o, &[keys::META, keys::IN, keys::IL, keys::IE]);
        if tags + decls != 1 {
            self.fail(ErrorKind::UnknownRecord);
        }
        if has(o, keys::META) {
            Record::Meta
        } else if has(o, keys::IN) {
            Record::Name
        } else if has(o, keys::IL) {
            Record::Level
        } else if has(o, keys::IE) {
            Record::Expr
        } else {
            Record::Decl
        }
    }

    // Values.

    fn val(&mut self, o: &Obj, k: usize) -> Range {
        let r = o.vals[k];
        if r.start == NONE {
            self.fail(ErrorKind::MissingKey);
        }
        r
    }

    fn uint(&mut self, b: &[u8], o: &Obj, k: usize) -> u64 {
        let r = self.val(o, k);
        self.scan.uint(b, r)
    }

    fn uint32(&mut self, b: &[u8], o: &Obj, k: usize) -> u32 {
        let r = self.val(o, k);
        self.scan.uint32(b, r)
    }

    fn boolean(&mut self, b: &[u8], o: &Obj, k: usize) -> bool {
        let r = self.val(o, k);
        if self.ok() {
            self.scan.boolean(b, r)
        } else {
            false
        }
    }

    /// Decodes the string of key `k` into `self.scan.buf`.
    fn string(&mut self, b: &[u8], o: &Obj, k: usize) {
        let r = self.val(o, k);
        self.scan.string(b, r);
    }

    fn object(&mut self, b: &[u8], o: &Obj, k: usize) -> Obj {
        let r = self.val(o, k);
        self.object_at(b, r)
    }

    fn object_at(&mut self, b: &[u8], r: Range) -> Obj {
        let mut o = Obj::empty();
        if self.ok() {
            self.scan.object(b, r.start, &mut o);
        }
        o
    }

    fn array(&mut self, b: &[u8], o: &Obj, k: usize) -> Vec<Range> {
        let r = self.val(o, k);
        self.scan.array(b, r)
    }

    fn safety_of_unsafe(&mut self, b: &[u8], o: &Obj) -> Safety {
        if self.boolean(b, o, keys::IS_UNSAFE) {
            Safety::Unsafe
        } else {
            Safety::Safe
        }
    }

    // References to earlier records.

    fn name_ref(&mut self, k: u64) -> NameId {
        let v = self.names.get(k);
        if v == UNDEF {
            self.fail(ErrorKind::UndefinedIndex);
            NameId(0)
        } else {
            NameId(low(v))
        }
    }

    fn level_ref(&mut self, k: u64) -> LevelId {
        let v = self.levels.get(k);
        if v == UNDEF {
            self.fail(ErrorKind::UndefinedIndex);
            LevelId(0)
        } else {
            LevelId(low(v))
        }
    }

    fn expr_ref(&mut self, k: u64) -> ExprId {
        let v = self.exprs.get(k);
        if v == UNDEF || v == LAZY.0 {
            self.fail(ErrorKind::UndefinedIndex);
            ExprId(0)
        } else {
            ExprId(v)
        }
    }

    fn name_at(&mut self, b: &[u8], o: &Obj, k: usize) -> NameId {
        let v = self.uint(b, o, k);
        if self.ok() {
            self.name_ref(v)
        } else {
            NameId(0)
        }
    }

    fn level_at(&mut self, b: &[u8], o: &Obj, k: usize) -> LevelId {
        let v = self.uint(b, o, k);
        if self.ok() {
            self.level_ref(v)
        } else {
            LevelId(0)
        }
    }

    fn expr_at(&mut self, b: &[u8], o: &Obj, k: usize) -> ExprId {
        let v = self.uint(b, o, k);
        if self.ok() {
            self.expr_ref(v)
        } else {
            ExprId(0)
        }
    }

    /// `expr_at` for the value of a theorem. If the parse skipped the line of the value (`skip_line`), the result is `LAZY`.
    fn value_at(&mut self, b: &[u8], o: &Obj, k: usize) -> ExprId {
        let v = self.uint(b, o, k);
        if self.ok() && self.exprs.get(v) == LAZY.0 {
            LAZY
        } else if self.ok() {
            self.expr_ref(v)
        } else {
            ExprId(0)
        }
    }

    /// The array of name indices of key `k`.
    fn names_at(&mut self, b: &[u8], o: &Obj, k: usize) -> Vec<NameId> {
        let items = self.array(b, o, k);
        let mut out = Vec::with_capacity(items.len());
        let mut i = 0;
        while i < items.len() && self.ok() {
            let v = self.scan.uint(b, items[i]);
            let n = self.name_ref(v);
            out.push(n);
            i += 1;
        }
        out
    }

    /// The bytes of the index tables of the parser, without the allocator overhead.
    pub fn bytes(&self) -> usize {
        (self.names.slots.capacity() + self.levels.slots.capacity() + self.exprs.slots.capacity())
            * core::mem::size_of::<Raw>()
    }

    /// The length and the capacity of the index table of `which`.
    fn slots_size(&self, which: Record) -> (usize, usize) {
        match which {
            Record::Name => (self.names.slots.len(), self.names.slots.capacity()),
            Record::Level => (self.levels.slots.len(), self.levels.slots.capacity()),
            _ => (self.exprs.slots.len(), self.exprs.slots.capacity()),
        }
    }

    /// Defines index `k` of a table. Index 0 of the name and level tables is defined from the start. If the table must grow above the memory budget of the store, the store is full (spec 05.11.1).
    fn define(&mut self, store: &Store, which: Record, k: u64, v: Raw) {
        if k > MAX_TABLE_INDEX {
            self.fail(ErrorKind::IndexLimit);
        }
        if self.ok() {
            let (len, cap) = self.slots_size(which);
            let want = k as usize + 1;
            if want > len && want > cap {
                let grown = if want > cap * 2 { want } else { cap * 2 };
                let extra = (grown - cap) * core::mem::size_of::<Raw>();
                if store.over_budget(self.bytes() + extra) {
                    self.fail(ErrorKind::StoreFull);
                }
            }
        }
        if self.ok() {
            let t = match which {
                Record::Name => &mut self.names,
                Record::Level => &mut self.levels,
                _ => &mut self.exprs,
            };
            while (t.slots.len() as u64) <= k {
                t.slots.push(UNDEF);
            }
            if t.slots[k as usize] != UNDEF {
                self.scan.fail(ErrorKind::DuplicateIndex);
            } else {
                t.slots[k as usize] = v;
            }
        }
    }

    // Records.

    fn meta(&mut self, b: &[u8], o: &Obj) {
        let m = self.object(b, o, keys::META);
        let f = self.object(b, &m, keys::FORMAT);
        self.string(b, &f, keys::VERSION);
        if self.ok() {
            self.format_version = self.scan.buf.clone();
            let (major, minor, good) = version(&self.scan.buf);
            if !good || major != 3 || minor > KNOWN_MINOR {
                self.fail(ErrorKind::UnknownVersion);
            }
        }
        if self.ok() && has(&m, keys::LEAN) {
            let l = self.object(b, &m, keys::LEAN);
            if self.ok() && has(&l, keys::VERSION) {
                self.string(b, &l, keys::VERSION);
                self.lean_version = self.scan.buf.clone();
            }
        }
    }

    fn name_record(&mut self, store: &mut Store, b: &[u8], o: &Obj) {
        let k = self.uint(b, o, keys::IN);
        if count(o, &[keys::STR, keys::NUM]) != 1 {
            self.fail(ErrorKind::UnknownRecord);
        }
        let mut id = NameId(0);
        if has(o, keys::STR) {
            let s = self.object(b, o, keys::STR);
            let pre = self.name_at(b, &s, keys::PRE);
            self.string(b, &s, keys::STR);
            if self.ok() {
                id = store.name_str_bytes(pre, &self.scan.buf);
            }
        } else {
            let s = self.object(b, o, keys::NUM);
            let pre = self.name_at(b, &s, keys::PRE);
            let i = self.uint(b, &s, keys::I);
            if self.ok() {
                id = store.name_num(pre, i);
            }
        }
        self.define(store, Record::Name, k, raw(id.0));
    }

    fn level_record(&mut self, store: &mut Store, b: &[u8], o: &Obj) {
        let k = self.uint(b, o, keys::IL);
        if count(o, &[keys::SUCC, keys::MAX, keys::IMAX, keys::PARAM]) != 1 {
            self.fail(ErrorKind::UnknownRecord);
        }
        let mut id = LevelId(0);
        if has(o, keys::SUCC) {
            let l = self.level_at(b, o, keys::SUCC);
            if self.ok() {
                id = store.level_succ(l);
            }
        } else if has(o, keys::PARAM) {
            let n = self.name_at(b, o, keys::PARAM);
            if self.ok() {
                id = store.level_param(n);
            }
        } else {
            let is_max = has(o, keys::MAX);
            let items = self.array(b, o, if is_max { keys::MAX } else { keys::IMAX });
            if self.ok() && items.len() != 2 {
                self.fail(ErrorKind::WrongType);
            }
            if self.ok() {
                let x = self.scan.uint(b, items[0]);
                let y = self.scan.uint(b, items[1]);
                let lx = self.level_ref(x);
                let ly = self.level_ref(y);
                if self.ok() {
                    id = if is_max {
                        store.level_max(lx, ly)
                    } else {
                        store.level_imax(lx, ly)
                    };
                }
            }
        }
        self.define(store, Record::Level, k, raw(id.0));
    }

    fn expr_record(&mut self, store: &mut Store, b: &[u8], o: &Obj) {
        let k = self.uint(b, o, keys::IE);
        let kinds = [
            keys::BVAR,
            keys::SORT,
            keys::CONST,
            keys::APP,
            keys::LAM,
            keys::FORALL_E,
            keys::LET_E,
            keys::PROJ,
            keys::NAT_VAL,
            keys::STR_VAL,
            keys::MDATA,
        ];
        if count(o, &kinds) != 1 {
            self.fail(ErrorKind::UnknownRecord);
        }
        let mut which = keys::COUNT;
        let mut i = 0;
        while i < kinds.len() {
            if has(o, kinds[i]) {
                which = kinds[i];
            }
            i += 1;
        }
        let id = if self.ok() {
            self.expr_node(store, b, o, which)
        } else {
            ExprId(0)
        };
        self.define(store, Record::Expr, k, id.0);
    }

    /// Makes the node of an expression record. `which` is the key of the node kind.
    fn expr_node(&mut self, store: &mut Store, b: &[u8], o: &Obj, which: usize) -> ExprId {
        let mut id = ExprId(0);
        match which {
            keys::BVAR => {
                let i = self.uint32(b, o, keys::BVAR);
                if self.ok() {
                    id = store.mk_bvar(i);
                }
            }
            keys::SORT => {
                let l = self.level_at(b, o, keys::SORT);
                if self.ok() {
                    id = store.mk_sort(l);
                }
            }
            keys::CONST => {
                let c = self.object(b, o, keys::CONST);
                let n = self.name_at(b, &c, keys::NAME);
                let ls = self.level_list(store, b, &c, keys::US);
                if self.ok() {
                    id = store.mk_const(n, ls);
                }
            }
            keys::APP => {
                let a = self.object(b, o, keys::APP);
                let f = self.expr_at(b, &a, keys::FN);
                let x = self.expr_at(b, &a, keys::ARG);
                if self.ok() {
                    id = store.mk_app_once(f, x);
                }
            }
            keys::LAM | keys::FORALL_E => {
                let a = self.object(b, o, which);
                let n = self.name_at(b, &a, keys::NAME);
                let dom = self.expr_at(b, &a, keys::TYPE);
                let body = self.expr_at(b, &a, keys::BODY);
                self.string(b, &a, keys::BINDER_INFO);
                let info = self.binder_info();
                if self.ok() {
                    id = if which == keys::LAM {
                        store.mk_lam(n, info, dom, body)
                    } else {
                        store.mk_pi(n, info, dom, body)
                    };
                }
            }
            keys::LET_E => {
                let a = self.object(b, o, keys::LET_E);
                let n = self.name_at(b, &a, keys::NAME);
                let ty = self.expr_at(b, &a, keys::TYPE);
                let v = self.expr_at(b, &a, keys::VALUE);
                let body = self.expr_at(b, &a, keys::BODY);
                // `nondep` has no effect on checking (spec 07.1.2), but it must be a boolean.
                self.boolean(b, &a, keys::NONDEP);
                if self.ok() {
                    id = store.mk_let(n, ty, v, body);
                }
            }
            keys::PROJ => {
                let a = self.object(b, o, keys::PROJ);
                let n = self.name_at(b, &a, keys::TYPE_NAME);
                let i = self.uint32(b, &a, keys::IDX);
                let e = self.expr_at(b, &a, keys::STRUCT);
                if self.ok() {
                    id = store.mk_proj(n, i, e);
                }
            }
            keys::NAT_VAL => {
                self.string(b, o, keys::NAT_VAL);
                let n = self.nat_literal();
                if self.ok() {
                    let nid = store.intern_nat(n);
                    id = store.mk_nat_lit(nid);
                }
            }
            keys::STR_VAL => {
                self.string(b, o, keys::STR_VAL);
                if self.ok() {
                    let s = store.intern_str(&self.scan.buf);
                    id = store.mk_str_lit(s);
                }
            }
            _ => {
                // `mdata`: the index names the inner expression. The data is checked as JSON only.
                let a = self.object(b, o, keys::MDATA);
                self.val(&a, keys::DATA);
                id = self.expr_at(b, &a, keys::EXPR);
            }
        }
        id
    }

    /// The binder information in `self.scan.buf`.
    fn binder_info(&mut self) -> BinderInfo {
        let s = &self.scan;
        if s.buf_is(b"default") {
            BinderInfo::Default
        } else if s.buf_is(b"implicit") {
            BinderInfo::Implicit
        } else if s.buf_is(b"instImplicit") {
            BinderInfo::InstImplicit
        } else if s.buf_is(b"strictImplicit") {
            BinderInfo::StrictImplicit
        } else {
            self.scan.fail(ErrorKind::BadEnumValue);
            BinderInfo::Default
        }
    }

    /// The natural number in `self.scan.buf`.
    fn nat_literal(&mut self) -> Nat {
        let s = &self.scan.buf;
        let mut good = s.len() > 0 && !(s.len() > 1 && s[0] == b'0');
        let mut i = 0;
        while good && i < s.len() {
            good = s[i] >= b'0' && s[i] <= b'9';
            i += 1;
        }
        if !self.ok() {
            Nat::zero()
        } else if !good {
            self.fail(ErrorKind::BadNatLiteral);
            Nat::zero()
        } else if s.len() > MAX_NAT_DIGITS {
            self.fail(ErrorKind::NatTooLarge);
            Nat::zero()
        } else {
            match Nat::from_decimal(s) {
                Some(n) => {
                    if n.bits() > MAX_NAT_BITS {
                        self.fail(ErrorKind::NatTooLarge);
                    }
                    n
                }
                None => {
                    self.fail(ErrorKind::BadNatLiteral);
                    Nat::zero()
                }
            }
        }
    }

    /// The level list of key `k`.
    fn level_list(&mut self, store: &mut Store, b: &[u8], o: &Obj, k: usize) -> LevelListId {
        let items = self.array(b, o, k);
        let mut ls = Vec::with_capacity(items.len());
        let mut i = 0;
        while i < items.len() && self.ok() {
            let v = self.scan.uint(b, items[i]);
            let l = self.level_ref(v);
            ls.push(l);
            i += 1;
        }
        if self.ok() {
            store.level_list(&ls)
        } else {
            LevelListId(0)
        }
    }

    fn decl_record(&mut self, b: &[u8], o: &Obj) -> Option<Decl> {
        let d = if has(o, keys::AXIOM) {
            let a = self.object(b, o, keys::AXIOM);
            Decl::Axiom(Axiom {
                name: self.name_at(b, &a, keys::NAME),
                lparams: self.names_at(b, &a, keys::LEVEL_PARAMS),
                ty: self.expr_at(b, &a, keys::TYPE),
                safety: self.safety_of_unsafe(b, &a),
            })
        } else if has(o, keys::DEF) {
            let a = self.object(b, o, keys::DEF);
            Decl::Defn(Defn {
                name: self.name_at(b, &a, keys::NAME),
                lparams: self.names_at(b, &a, keys::LEVEL_PARAMS),
                ty: self.expr_at(b, &a, keys::TYPE),
                value: self.expr_at(b, &a, keys::VALUE),
                hints: self.hints(b, &a),
                safety: self.safety(b, &a),
                all: self.names_at(b, &a, keys::ALL),
            })
        } else if has(o, keys::THM) {
            let a = self.object(b, o, keys::THM);
            Decl::Thm(Thm {
                name: self.name_at(b, &a, keys::NAME),
                lparams: self.names_at(b, &a, keys::LEVEL_PARAMS),
                ty: self.expr_at(b, &a, keys::TYPE),
                value: self.value_at(b, &a, keys::VALUE),
                all: self.names_at(b, &a, keys::ALL),
            })
        } else {
            self.decl_rest(b, o)
        };
        if self.ok() { Some(d) } else { None }
    }

    fn decl_rest(&mut self, b: &[u8], o: &Obj) -> Decl {
        if has(o, keys::OPAQUE) {
            let a = self.object(b, o, keys::OPAQUE);
            Decl::Opaque(Opaque {
                name: self.name_at(b, &a, keys::NAME),
                lparams: self.names_at(b, &a, keys::LEVEL_PARAMS),
                ty: self.expr_at(b, &a, keys::TYPE),
                value: self.expr_at(b, &a, keys::VALUE),
                safety: self.safety_of_unsafe(b, &a),
                all: self.names_at(b, &a, keys::ALL),
            })
        } else if has(o, keys::QUOT) {
            let a = self.object(b, o, keys::QUOT);
            Decl::Quot(Quot {
                name: self.name_at(b, &a, keys::NAME),
                lparams: self.names_at(b, &a, keys::LEVEL_PARAMS),
                ty: self.expr_at(b, &a, keys::TYPE),
                kind: self.quot_kind(b, &a),
            })
        } else {
            let a = self.object(b, o, keys::INDUCTIVE);
            Decl::Induct(self.inductive(b, &a))
        }
    }

    fn safety(&mut self, b: &[u8], o: &Obj) -> Safety {
        self.string(b, o, keys::SAFETY);
        let s = &self.scan;
        if s.buf_is(b"safe") {
            Safety::Safe
        } else if s.buf_is(b"unsafe") {
            Safety::Unsafe
        } else if s.buf_is(b"partial") {
            Safety::Partial
        } else {
            self.fail(ErrorKind::BadEnumValue);
            Safety::Safe
        }
    }

    fn hints(&mut self, b: &[u8], o: &Obj) -> Hints {
        let r = self.val(o, keys::HINTS);
        if !self.ok() {
            Hints::Opaque
        } else if at(b, r.start) == b'{' {
            let h = self.object_at(b, r);
            Hints::Regular(self.uint32(b, &h, keys::REGULAR))
        } else {
            self.scan.string(b, r);
            let s = &self.scan;
            if s.buf_is(b"opaque") {
                Hints::Opaque
            } else if s.buf_is(b"abbrev") {
                Hints::Abbrev
            } else {
                self.fail(ErrorKind::BadEnumValue);
                Hints::Opaque
            }
        }
    }

    fn quot_kind(&mut self, b: &[u8], o: &Obj) -> QuotKind {
        self.string(b, o, keys::KIND);
        let s = &self.scan;
        if s.buf_is(b"type") {
            QuotKind::Type
        } else if s.buf_is(b"ctor") {
            QuotKind::Ctor
        } else if s.buf_is(b"lift") {
            QuotKind::Lift
        } else if s.buf_is(b"ind") {
            QuotKind::Ind
        } else {
            self.fail(ErrorKind::BadEnumValue);
            QuotKind::Type
        }
    }

    fn inductive(&mut self, b: &[u8], o: &Obj) -> Induct {
        let types = self.array(b, o, keys::TYPES);
        let ctors = self.array(b, o, keys::CTORS);
        let recs = self.array(b, o, keys::RECS);
        let mut d = Induct {
            types: Vec::with_capacity(types.len()),
            ctors: Vec::with_capacity(ctors.len()),
            recs: Vec::with_capacity(recs.len()),
        };
        let mut i = 0;
        while i < types.len() && self.ok() {
            let t = self.object_at(b, types[i]);
            d.types.push(InductType {
                name: self.name_at(b, &t, keys::NAME),
                lparams: self.names_at(b, &t, keys::LEVEL_PARAMS),
                ty: self.expr_at(b, &t, keys::TYPE),
                num_params: self.uint32(b, &t, keys::NUM_PARAMS),
                num_indices: self.uint32(b, &t, keys::NUM_INDICES),
                all: self.names_at(b, &t, keys::ALL),
                ctors: self.names_at(b, &t, keys::CTORS),
                num_nested: self.uint32(b, &t, keys::NUM_NESTED),
                is_rec: self.boolean(b, &t, keys::IS_REC),
                is_reflexive: self.boolean(b, &t, keys::IS_REFLEXIVE),
                safety: self.safety_of_unsafe(b, &t),
            });
            i += 1;
        }
        i = 0;
        while i < ctors.len() && self.ok() {
            let c = self.object_at(b, ctors[i]);
            d.ctors.push(Ctor {
                name: self.name_at(b, &c, keys::NAME),
                lparams: self.names_at(b, &c, keys::LEVEL_PARAMS),
                ty: self.expr_at(b, &c, keys::TYPE),
                induct: self.name_at(b, &c, keys::INDUCT),
                cidx: self.uint32(b, &c, keys::CIDX),
                num_params: self.uint32(b, &c, keys::NUM_PARAMS),
                num_fields: self.uint32(b, &c, keys::NUM_FIELDS),
                safety: self.safety_of_unsafe(b, &c),
            });
            i += 1;
        }
        i = 0;
        while i < recs.len() && self.ok() {
            let r = self.object_at(b, recs[i]);
            let rule_items = self.array(b, &r, keys::RULES);
            let mut rules = Vec::with_capacity(rule_items.len());
            let mut j = 0;
            while j < rule_items.len() && self.ok() {
                let x = self.object_at(b, rule_items[j]);
                rules.push(RecRule {
                    ctor: self.name_at(b, &x, keys::CTOR),
                    nfields: self.uint32(b, &x, keys::NFIELDS),
                    rhs: self.expr_at(b, &x, keys::RHS),
                });
                j += 1;
            }
            d.recs.push(Rec {
                name: self.name_at(b, &r, keys::NAME),
                lparams: self.names_at(b, &r, keys::LEVEL_PARAMS),
                ty: self.expr_at(b, &r, keys::TYPE),
                all: self.names_at(b, &r, keys::ALL),
                num_params: self.uint32(b, &r, keys::NUM_PARAMS),
                num_indices: self.uint32(b, &r, keys::NUM_INDICES),
                num_motives: self.uint32(b, &r, keys::NUM_MOTIVES),
                num_minors: self.uint32(b, &r, keys::NUM_MINORS),
                k: self.boolean(b, &r, keys::K),
                rules,
                safety: self.safety_of_unsafe(b, &r),
            });
            i += 1;
        }
        d
    }
}

/// The position of the first newline of `b`, or the length of `b` if `b` has no newline. The search reads 8 bytes at a time.
fn newline(b: &[u8]) -> usize {
    let mut i = 0;
    let mut found = false;
    while !found && i + 8 <= b.len() {
        // A byte of `x` is zero where the word has a newline. The high bit of a byte of `y` is 1 if the byte of `x` is not zero, and the sums stay in their bytes, so they have no overflow.
        let x = fast::word(b, i) ^ (fast::ONES * b'\n' as u64);
        let low7 = fast::ONES * 0x7F;
        let y = ((x & low7) + low7) | x;
        if y & (fast::ONES * 0x80) == fast::ONES * 0x80 {
            i += 8;
        } else {
            found = true;
        }
    }
    while i < b.len() && b[i] != b'\n' {
        i += 1;
    }
    i
}

fn has(o: &Obj, k: usize) -> bool {
    o.vals[k].start != NONE
}

fn count(o: &Obj, ks: &[usize]) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < ks.len() {
        if has(o, ks[i]) {
            n += 1;
        }
        i += 1;
    }
    n
}

/// The major and minor numbers of a version string `major.minor.patch`. The third result is false if the string has another form.
fn version(s: &[u8]) -> (u64, u64, bool) {
    let mut parts: [u64; 3] = [0, 0, 0];
    let mut digits: [usize; 3] = [0, 0, 0];
    let mut p = 0;
    let mut good = true;
    let mut i = 0;
    while good && i < s.len() {
        let c = s[i];
        if c == b'.' {
            p += 1;
            good = p < 3;
        } else if c >= b'0' && c <= b'9' && digits[p] < 9 {
            parts[p] = parts[p] * 10 + (c - b'0') as u64;
            digits[p] += 1;
        } else {
            good = false;
        }
        i += 1;
    }
    good = good && p == 2 && digits[0] > 0 && digits[1] > 0 && digits[2] > 0;
    (parts[0], parts[1], good)
}

/// A parsed export: the declarations in input order and the facts of the meta line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Export {
    pub decls: Vec<Decl>,
    /// The `lean.version` string of the meta line, or empty.
    pub lean_version: Vec<u8>,
    /// The `format.version` string of the meta line.
    pub format_version: Vec<u8>,
}

/// Parses a whole NDJSON export into `store`. The result is the declarations in input order, or the first error.
pub fn parse(store: &mut Store, input: &[u8]) -> Result<Vec<Decl>, Error> {
    match parse_export(store, input) {
        Ok(x) => Ok(x.decls),
        Err(e) => Err(e),
    }
}

/// Parses a whole NDJSON export into `store`, as `parse` does, and also gives the facts of the meta line.
pub fn parse_export(store: &mut Store, input: &[u8]) -> Result<Export, Error> {
    parse_export_with(store, input, true)
}

/// Parses a whole NDJSON export, as `parse_export` does. If `fast` is false, the parser does not use the template fast path (spec perf/05.3). The result is the same for each value of `fast`. The tests and the fuzz target use this to compare the two paths.
pub fn parse_export_with(store: &mut Store, input: &[u8], fast: bool) -> Result<Export, Error> {
    let mut s = Stream::new();
    s.set_fast(fast);
    let mut tail = false;
    let mut start = 0;
    while s.ok() && start < input.len() {
        let mut j = start;
        while j < input.len() && input[j] != b'\n' {
            j += 1;
        }
        if j == input.len() {
            tail = true;
        } else {
            s.line(store, &input[start..j]);
        }
        start = j + 1;
    }
    s.end(tail)
}

/// An export parse that takes the input one line at a time. The caller does not need to keep the whole input in memory. `parse_export` uses this type, so the two give the same result.
#[derive(Debug)]
pub struct Stream {
    p: Parser,
    decls: Vec<Decl>,
    failed: bool,
    err: Error,
}

impl Default for Stream {
    fn default() -> Stream {
        Stream::new()
    }
}

impl Stream {
    /// A parse with no input.
    pub fn new() -> Stream {
        Stream {
            p: Parser::new(),
            decls: Vec::new(),
            failed: false,
            err: Error {
                line: 0,
                kind: ErrorKind::EmptyLine,
            },
        }
    }

    /// False after the first error. The parse ignores the lines after an error.
    pub fn ok(&self) -> bool {
        !self.failed
    }

    /// Turns the template fast path of the parser on or off (`Parser::set_fast`).
    pub fn set_fast(&mut self, on: bool) {
        self.p.set_fast(on);
    }

    /// The number of lines that the template fast path read.
    pub fn fast_lines(&self) -> u64 {
        self.p.fast_lines()
    }

    /// The bytes of the index tables and of the list of declarations, without the allocator overhead and without the vectors inside the declarations.
    pub fn bytes(&self) -> usize {
        self.p.bytes() + self.decls.capacity() * core::mem::size_of::<Decl>()
    }

    /// Reads one line, without its newline. If the list of declarations must grow above the memory budget of the store, the parse stops with the error `StoreFull` (spec 05.11.1).
    pub fn line(&mut self, store: &mut Store, b: &[u8]) {
        if !self.failed {
            let r = self.p.line(store, b);
            self.take(store, r);
        }
    }

    /// Reads all the lines of `b`, which must end with a newline. Each line ends at a newline. This gives the same result as `line` on each line of `b`, but the fast path finds the end of each line that it reads, so the caller does not search `b` for each newline first (spec perf/05.9). After an error, the function reads no more lines.
    pub fn block(&mut self, store: &mut Store, b: &[u8]) {
        let mut pos = 0;
        while !self.failed && pos < b.len() {
            // This is `line_at` and `take`. A line that the fast path read with no error gives `Ok(None)`, and `take` does nothing with it, so the loop does not make the result.
            let fast = self.p.line_start(store, &b[pos..]);
            if fast && self.p.fast_done(store) {
                pos = pos + self.p.fast_end + 1;
            } else {
                let (r, end) = self.p.line_end(store, &b[pos..], fast);
                self.take(store, r);
                pos = pos + end + 1;
            }
        }
    }

    /// Keeps the result `r` of one line: a declaration goes to the list, and an error stops the parse.
    fn take(&mut self, store: &Store, r: Result<Option<Decl>, Error>) {
        match r {
            Ok(Some(d)) => {
                if self.decls.len() == self.decls.capacity()
                    && store.over_budget(
                        self.bytes() + self.decls.capacity().max(4) * core::mem::size_of::<Decl>(),
                    )
                {
                    self.failed = true;
                    self.err = Error {
                        line: self.p.lines(),
                        kind: ErrorKind::StoreFull,
                    };
                } else {
                    self.decls.push(d);
                }
            }
            Ok(None) => {}
            Err(e) => {
                self.failed = true;
                self.err = e;
            }
        }
    }

    /// Reads one line with `Parser::skip_line`. The line must be an expression line of the value of one theorem.
    pub fn skip(&mut self, store: &mut Store, b: &[u8]) {
        if !self.failed {
            match self.p.skip_line(store, b) {
                Ok(()) => {}
                Err(e) => {
                    self.failed = true;
                    self.err = e;
                }
            }
        }
    }

    /// Stops the parse with the error `StoreFull` at the next line. The caller uses this when a line does not fit in the memory budget. After an earlier error, this does nothing.
    pub fn full(&mut self) {
        if !self.failed {
            self.failed = true;
            self.err = Error {
                line: self.p.lines() + 1,
                kind: ErrorKind::StoreFull,
            };
        }
    }

    /// Ends the parse. `tail` is true if the input has bytes after its last newline, which is a truncated line.
    pub fn end(self, tail: bool) -> Result<Export, Error> {
        let (r, _) = self.end_keep(tail);
        r
    }

    /// `end`, and the parser, whose index tables `reload_line` needs.
    pub fn end_keep(self, tail: bool) -> (Result<Export, Error>, Parser) {
        let mut failed = self.failed;
        let mut err = self.err;
        if !failed && tail {
            failed = true;
            err = Error {
                line: self.p.lines() + 1,
                kind: ErrorKind::TruncatedLine,
            };
        }
        if !failed && self.p.lines() == 0 {
            failed = true;
            err = Error {
                line: 1,
                kind: ErrorKind::NoMeta,
            };
        }
        let mut p = self.p;
        if failed {
            (Err(err), p)
        } else {
            let lean_version = core::mem::take(&mut p.lean_version);
            let format_version = core::mem::take(&mut p.format_version);
            (
                Ok(Export {
                    decls: self.decls,
                    lean_version,
                    format_version,
                }),
                p,
            )
        }
    }
}
