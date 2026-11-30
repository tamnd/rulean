//! The environment: the constants that the checker has added (spec 04.7 and 05.9).
//!
//! The environment is an array indexed by the name handle. The store interns names, so the handles are dense and a lookup is one array access. The fields follow `declaration.h` of the official kernel v4.35.0.

use alloc::vec::Vec;
use rulean_format::{Hints, QuotKind, Safety};
use rulean_store::ids::LAZY;
use rulean_store::{ExprId, NameId};

/// The data of an inductive type (`inductive_val`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductInfo {
    pub nparams: u32,
    pub nindices: u32,
    /// The names of the types of the mutual block.
    pub all: Vec<NameId>,
    pub ctors: Vec<NameId>,
    pub nnested: u32,
    pub is_rec: bool,
    pub is_reflexive: bool,
}

/// The data of a constructor (`constructor_val`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CtorInfo {
    pub induct: NameId,
    pub cidx: u32,
    pub nparams: u32,
    pub nfields: u32,
}

/// One rule of a recursor (`recursor_rule`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RuleInfo {
    pub ctor: NameId,
    pub nfields: u32,
    pub rhs: ExprId,
}

/// The data of a recursor (`recursor_val`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecInfo {
    pub all: Vec<NameId>,
    pub nparams: u32,
    pub nindices: u32,
    pub nmotives: u32,
    pub nminors: u32,
    pub rules: Vec<RuleInfo>,
    pub k: bool,
}

impl RecInfo {
    /// The position of the major premise (`get_major_idx`).
    pub fn major_idx(&self) -> u32 {
        self.nparams + self.nmotives + self.nminors + self.nindices
    }
}

/// The kind and the kind data of a constant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstKind {
    Axiom,
    Defn { value: ExprId, hints: Hints },
    Thm { value: ExprId },
    Opaque { value: ExprId },
    Quot { kind: QuotKind },
    Induct(InductInfo),
    Ctor(CtorInfo),
    Rec(RecInfo),
}

/// A constant of the environment (`constant_info`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstInfo {
    pub name: NameId,
    pub lparams: Vec<NameId>,
    pub ty: ExprId,
    /// The safety. A theorem and a quotient constant are always safe.
    pub safety: Safety,
    pub kind: ConstKind,
}

impl ConstInfo {
    /// True for an unsafe constant (`is_unsafe`). A partial definition is not unsafe.
    pub fn is_unsafe(&self) -> bool {
        self.safety == Safety::Unsafe
    }

    /// True for a partial definition.
    pub fn is_partial_defn(&self) -> bool {
        match self.kind {
            ConstKind::Defn { .. } => self.safety == Safety::Partial,
            _ => false,
        }
    }

    /// The value of a definition or a theorem (`has_value` and `get_value`). Other constants have no value for reduction. A theorem whose value the parse did not read (`LAZY`, spec perf/20.5) gives `None`, and the caller notes it with `Checker::note_lazy`.
    pub fn value(&self) -> Option<ExprId> {
        match self.kind {
            ConstKind::Defn { value, .. } => Some(value),
            ConstKind::Thm { value } if value != LAZY => Some(value),
            _ => None,
        }
    }

    /// True for a theorem whose value the parse did not read.
    pub fn is_lazy(&self) -> bool {
        matches!(self.kind, ConstKind::Thm { value } if value == LAZY)
    }

    /// The reducibility hint (`get_hints`). A constant that is not a definition is opaque.
    pub fn hints(&self) -> Hints {
        match self.kind {
            ConstKind::Defn { hints, .. } => hints,
            _ => Hints::Opaque,
        }
    }

    /// True for an inductive type.
    pub fn is_induct(&self) -> bool {
        matches!(self.kind, ConstKind::Induct(_))
    }

    /// True for a constructor.
    pub fn is_ctor(&self) -> bool {
        matches!(self.kind, ConstKind::Ctor(_))
    }
}

/// The relative priority of two hints for lazy delta reduction (`compare` of `declaration.cpp`). A negative value means: unfold the first. A positive value means: unfold the second. Zero means: unfold both.
pub fn compare_hints(h1: Hints, h2: Hints) -> i32 {
    match (h1, h2) {
        (Hints::Regular(a), Hints::Regular(b)) => {
            if a == b {
                0
            } else if a > b {
                -1
            } else {
                1
            }
        }
        (Hints::Opaque, Hints::Opaque) => 0,
        (Hints::Abbrev, Hints::Abbrev) => 0,
        (Hints::Opaque, _) => 1,
        (_, Hints::Opaque) => -1,
        (Hints::Abbrev, _) => -1,
        (_, Hints::Abbrev) => 1,
    }
}

/// The constants of a run.
///
/// `slot` maps a name handle to the position of its constant plus 1, or to 0. A lookup returns the slot, and `at` gives the constant of a slot. This keeps references out of the return types (subset rule S10).
///
/// **Cut.** A worker of the scheduler sees only the constants before its declaration (spec 08.3.2). The environment of a worker has all the constants of the add stage, and `cut` is the number of constants that a lookup can see. A locked environment does not change its constants: `add` and `truncate` move the cut only. So a check runs in a worker with the same code as in a sequential run.
#[derive(Clone, Debug)]
pub struct Env {
    consts: Vec<ConstInfo>,
    slot: Vec<u32>,
    quot_init: bool,
    /// The number of constants when the quotient constants were added.
    quot_len: u32,
    /// The number of constants that a lookup can see. It is `u32::MAX` if the environment has no cut.
    cut: u32,
    /// True for the environment of a worker.
    locked: bool,
    /// The record of the lookups of `find`.
    rec: Record,
    /// The constants that the source of the checker added during a check (spec perf/06.2). The slot of `side[j]` is `SIDE + j + 1`. `settle` moves them to `consts` after the check, so a check that removes its own constants with `truncate` does not remove them.
    side: Vec<ConstInfo>,
    /// The positions in `consts` of the constants that `hide` hid. A constant at such a position is an orphan if the slot of its name is not the position. `settle` removes the orphans.
    orphans: Vec<usize>,
}

/// The first slot of the constants of `Env::side`. An environment has fewer constants than this.
const SIDE: u32 = 1 << 31;

/// The names that `find` looked up since `record_start` (spec 09.6.3). The mirror of `rulean-ffi` compares these names with the Lean environment after a check.
///
/// A lookup of the name `n` sets `mark[n]` to `epoch` and `block[n / 64]` to `epoch`, so `take_record` reads only the blocks with a lookup. A name that is not below `mark.len()` sets `over`. A name is known if `known[n]` is `known_epoch`. A lookup that finds no constant for a name that is not known sets `missed`. A copy of the environment gets an empty record.
///
/// With `source` on, the checker gives each name that is not known to its source before the lookup (spec perf/06.2).
#[derive(Debug, Default)]
struct Record {
    on: bool,
    over: bool,
    missed: bool,
    source: bool,
    epoch: u32,
    mark: Vec<u32>,
    block: Vec<u32>,
    known_epoch: u32,
    known: Vec<u32>,
}

impl Clone for Record {
    fn clone(&self) -> Record {
        Record::default()
    }
}

/// An empty environment with no cut, as `Env::new`.
impl Default for Env {
    fn default() -> Env {
        Env::new()
    }
}

impl Env {
    /// An empty environment.
    pub fn new() -> Env {
        Env {
            consts: Vec::new(),
            slot: Vec::new(),
            quot_init: false,
            quot_len: 0,
            cut: u32::MAX,
            locked: false,
            rec: Record::default(),
            side: Vec::new(),
            orphans: Vec::new(),
        }
    }

    /// The number of constants that a lookup can see.
    pub fn len(&self) -> usize {
        let n = self.consts.len();
        let c = self.cut as usize;
        if c < n { c } else { n }
    }

    /// The number of bytes of the arrays of the environment, without the allocator overhead and without the small arrays inside a constant.
    pub fn bytes(&self) -> usize {
        self.consts.capacity() * core::mem::size_of::<ConstInfo>() + self.slot.capacity() * 4
    }

    /// True if a lookup can see no constant.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The number of constants, with the constants after the cut.
    pub fn total(&self) -> usize {
        self.consts.len()
    }

    /// The slot of the constant with the name, or 0 if there is none or if the constant is after the cut (`find`). The record gets the name if it is on.
    pub fn find(&mut self, n: NameId) -> u32 {
        let s = self.peek(n);
        if self.rec.on {
            self.note(n, s == 0);
        }
        s
    }

    /// The slot of the constant with the name, as `find`, but the record does not get the name. The checker does not use this.
    pub fn peek(&self, n: NameId) -> u32 {
        let i = n.0 as usize;
        let s = if i < self.slot.len() { self.slot[i] } else { 0 };
        if s > self.cut { 0 } else { s }
    }

    /// Turns the source of the checker on or off (spec perf/06.2). With the source on, `wants` is true for each name that is not known.
    pub fn source_on(&mut self, on: bool) {
        self.rec.source = on;
    }

    /// True if the source is on and the name is not known. Then the checker gives the name to its source before the lookup.
    #[inline]
    pub fn wants(&self, n: NameId) -> bool {
        let r = &self.rec;
        let i = n.0 as usize;
        r.source && !(i < r.known.len() && r.known[i] == r.known_epoch)
    }

    /// Sets the flag of `missed`, so the check stops with the fault `Missed`. The source uses this if it cannot give the constant of a name.
    pub fn set_missed(&mut self) {
        self.rec.missed = true;
    }

    /// Adds the constant to the side list (`side`). The environment must have no constant with the name. The source of the checker uses this during a check.
    pub fn add_side(&mut self, c: ConstInfo) {
        let i = c.name.0 as usize;
        while self.slot.len() <= i {
            self.slot.push(0);
        }
        self.side.push(c);
        self.slot[i] = SIDE + self.side.len() as u32;
    }

    /// Makes the name known, and makes its constant an orphan, so a lookup of the name finds no constant. The source of the checker uses this during a check for a constant that the source does not have. A removal would move the slot of another constant, and the check can hold that slot. An add of the name after this call adds a new constant.
    pub fn hide(&mut self, n: NameId) {
        self.mark_known(n);
        let i = n.0 as usize;
        if i < self.slot.len() && self.slot[i] != 0 && self.slot[i] < SIDE {
            self.orphans.push((self.slot[i] - 1) as usize);
            self.slot[i] = 0;
        }
    }

    /// Moves the constants of the side list to the end of `consts`, and removes the orphans. The order of the constants changes, so the caller must hold no slot. The mirror of `rulean-ffi` calls this after a check.
    pub fn settle(&mut self) {
        let mut side = core::mem::take(&mut self.side);
        while let Some(c) = side.pop() {
            let i = c.name.0 as usize;
            self.consts.push(c);
            self.slot[i] = self.consts.len() as u32;
        }
        let orphans = core::mem::take(&mut self.orphans);
        let mut j = 0;
        while j < orphans.len() {
            let p = orphans[j];
            while p < self.consts.len() && self.is_orphan(p) {
                self.drop_at(p);
            }
            j += 1;
        }
    }

    /// True if the constant at the position `p` of `consts` is not the constant of its name.
    fn is_orphan(&self, p: usize) -> bool {
        let k = self.consts[p].name.0 as usize;
        !(k < self.slot.len() && self.slot[k] as usize == p + 1)
    }

    /// Removes the constant at the position `p` of `consts`. The last constant moves to the position, as in `remove`.
    fn drop_at(&mut self, p: usize) {
        let last = self.consts.pop();
        if let Some(c) = last
            && p < self.consts.len()
        {
            let k = c.name.0 as usize;
            if k < self.slot.len() && self.slot[k] as usize == self.consts.len() + 1 {
                self.slot[k] = (p + 1) as u32;
            }
            self.consts[p] = c;
        }
        let len = self.consts.len() as u32;
        if self.quot_len > len {
            self.quot_len = len;
        }
    }

    /// Adds the name to the record. `miss` is true if the lookup found no constant.
    fn note(&mut self, n: NameId, miss: bool) {
        let r = &mut self.rec;
        let i = n.0 as usize;
        if i < r.mark.len() {
            r.mark[i] = r.epoch;
            r.block[i / 64] = r.epoch;
        } else {
            r.over = true;
        }
        if miss && !(i < r.known.len() && r.known[i] == r.known_epoch) {
            r.missed = true;
        }
    }

    /// True if a lookup since `record_start` found no constant for a name that is not known. The checker then stops with the fault `Missed`.
    pub fn missed(&self) -> bool {
        self.rec.missed
    }

    /// Makes all the names not known.
    pub fn known_reset(&mut self) {
        let r = &mut self.rec;
        r.known_epoch = r.known_epoch.wrapping_add(1);
        if r.known_epoch == 0 {
            r.known.clear();
            r.known_epoch = 1;
        }
    }

    /// Makes the name known, so a lookup of the name that finds no constant does not set the flag of `missed`. The mirror of `rulean-ffi` marks the names for which it has the constant of the Lean environment, or for which the Lean environment has no constant.
    pub fn mark_known(&mut self, n: NameId) {
        let r = &mut self.rec;
        let i = n.0 as usize;
        if r.known_epoch == 0 {
            r.known_epoch = 1;
        }
        while r.known.len() <= i {
            r.known.push(0);
        }
        r.known[i] = r.known_epoch;
    }

    /// Starts a new record of the lookups of `find`. The record is empty, and it can hold the names below `names`. A lookup of another name sets the flag that `take_record` gives.
    pub fn record_start(&mut self, names: usize) {
        let r = &mut self.rec;
        r.epoch = r.epoch.wrapping_add(1);
        if r.epoch == 0 {
            r.mark.clear();
            r.block.clear();
            r.epoch = 1;
        }
        while r.mark.len() < names {
            r.mark.push(0);
        }
        while r.block.len() * 64 < r.mark.len() {
            r.block.push(0);
        }
        r.over = false;
        r.missed = false;
        r.on = true;
    }

    /// Stops the record. `find` does not record its lookups until the next `record_start`.
    pub fn record_stop(&mut self) {
        self.rec.on = false;
    }

    /// The names of the lookups since `record_start` or the last `take_record`, in the order of their handles, and true if a lookup had a name that the record cannot hold. The record becomes empty, and it continues to record if it is not stopped.
    pub fn take_record(&mut self) -> (Vec<NameId>, bool) {
        let r = &mut self.rec;
        let mut names = Vec::new();
        let e = r.epoch;
        for (b, blk) in r.block.iter_mut().enumerate() {
            if *blk != e {
                continue;
            }
            *blk = 0;
            let end = core::cmp::min(b * 64 + 64, r.mark.len());
            for (i, m) in r.mark[b * 64..end].iter_mut().enumerate() {
                if *m == e {
                    *m = 0;
                    names.push(NameId((b * 64 + i) as u32));
                }
            }
        }
        let over = r.over;
        r.over = false;
        (names, over)
    }

    /// The slot of the constant with the name, also after the cut, or 0 if there is none.
    pub fn find_any(&self, n: NameId) -> u32 {
        let i = n.0 as usize;
        if i < self.slot.len() { self.slot[i] } else { 0 }
    }

    /// Locks the environment for a worker. After this call, `add` and `truncate` move the cut only.
    pub fn lock(&mut self) {
        self.locked = true;
    }

    /// True for the environment of a worker.
    pub fn is_locked(&self) -> bool {
        self.locked
    }

    /// Sets the cut: a lookup sees only the first `n` constants (spec 08.3.2).
    pub fn set_cut(&mut self, n: u32) {
        self.cut = n;
    }

    /// True if the environment has a constant with the name.
    pub fn contains(&mut self, n: NameId) -> bool {
        self.find(n) != 0
    }

    /// Gives the value `v` to the theorem of the slot `s`, whose value the parse did not read. The value must be in the frozen tier. Another constant does not change.
    pub fn set_thm_value(&mut self, s: u32, v: ExprId) {
        let c = if s > SIDE {
            &mut self.side[(s - SIDE - 1) as usize]
        } else {
            &mut self.consts[(s - 1) as usize]
        };
        if c.is_lazy() {
            c.kind = ConstKind::Thm { value: v };
        }
    }

    /// The constant of a slot that `find` returned. The slot must not be 0.
    pub fn at(&self, s: u32) -> &ConstInfo {
        if s > SIDE {
            &self.side[(s - SIDE - 1) as usize]
        } else {
            &self.consts[(s - 1) as usize]
        }
    }

    /// Adds the constant. A constant with the same name is replaced (`add_core`). The callers check the name first.
    ///
    /// In a locked environment, the add stage added the constant already, at the position after the cut. Then the call moves the cut after the constant, and the constant is not changed.
    pub fn add(&mut self, c: ConstInfo) {
        if self.locked {
            let s = self.find_any(c.name);
            if s > self.cut {
                self.cut = s;
            }
        } else {
            self.add_new(c);
        }
    }

    fn add_new(&mut self, c: ConstInfo) {
        let i = c.name.0 as usize;
        while self.slot.len() <= i {
            self.slot.push(0);
        }
        let s = self.slot[i];
        if s == 0 {
            self.consts.push(c);
            let n = self.consts.len() as u32;
            self.slot[i] = n;
        } else if s > SIDE {
            let k = (s - SIDE - 1) as usize;
            self.side[k] = c;
        } else {
            let k = (s - 1) as usize;
            self.consts[k] = c;
        }
    }

    /// Removes the constants after the first `n`, so the environment is as it was when it had `n` constants. A check that fails after it added constants uses this.
    pub fn truncate(&mut self, n: usize) {
        if self.locked {
            if (n as u64) < (self.cut as u64) {
                self.cut = n as u32;
            }
        } else {
            self.truncate_new(n);
        }
    }

    fn truncate_new(&mut self, n: usize) {
        while self.consts.len() > n {
            let i = self.consts.len() - 1;
            let k = self.consts[i].name.0 as usize;
            // An orphan of `hide` is not the constant of its name.
            if self.slot[k] as usize == i + 1 {
                self.slot[k] = 0;
            }
            self.consts.pop();
        }
        // The quotient constants were added after the first `n` constants, so the environment did not have them.
        if self.quot_init && self.quot_len as usize > n {
            self.quot_init = false;
            self.quot_len = 0;
        }
    }

    /// Removes the constant with the name, and gives true if the environment had it. The last constant moves to the slot of the removed constant, so the order of the constants changes. A locked environment or an environment with a cut is not changed, because the order of its constants is the order of the add stage. The mirror of `rulean-ffi` uses this for a constant that the Lean environment does not have.
    pub fn remove(&mut self, n: NameId) -> bool {
        let s = self.find_any(n);
        if s == 0 || self.locked || self.cut != u32::MAX {
            return false;
        }
        let k = (s - 1) as usize;
        self.slot[n.0 as usize] = 0;
        let last = self.consts.pop();
        if let Some(c) = last
            && k < self.consts.len()
        {
            self.slot[c.name.0 as usize] = s;
            self.consts[k] = c;
        }
        let len = self.consts.len() as u32;
        if self.quot_len > len {
            self.quot_len = len;
        }
        true
    }

    /// True if the quotient constants were added before the cut (`is_quot_initialized`).
    pub fn quot_initialized(&self) -> bool {
        self.quot_init && self.quot_len as usize <= self.len()
    }

    /// Records that the quotient constants were added. A locked environment has the record of the add stage already.
    pub fn mark_quot_initialized(&mut self) {
        if !self.locked {
            self.quot_init = true;
            self.quot_len = self.consts.len() as u32;
        }
    }
}
