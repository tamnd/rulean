//! Expression nodes, side records and literals (spec 04.2).
//!
//! Each kind has its own node array, and each node has a side record of 8 bytes in a parallel array. One open-addressing table interns the nodes of all kinds. The hash of a node is structural: it mixes the kind seed with the hashes of the fields, not with their handles. So equal terms in two stores have equal hashes.
//!
//! The hash of a `lam`, `pi` or `let` node does not mix the binder name or the binder info. This is the method of Lean. Two terms that differ only in binder names and binder info have different handles but equal hashes. So the checker can use the hash to reject terms that are not alpha-equivalent (`expr_eq_fn` of the official kernel). The interning table compares the full node, so this costs only a longer probe walk when such terms occur.

use alloc::vec::Vec;
use rulean_nat::Nat;

use crate::hash;
use crate::ids::{
    APP_CODE, BinderInfo, ExprId, INDEX_BITS, KIND_COUNT, Kind, LevelId, LevelListId, MAX_INDEX,
    NameId, NatId, Raw, StrId, Tier, low, max_index, raw,
};
use crate::table::{Probe, Table};
use crate::{Base, Side, Store};

/// The value of a saturated loose bound variable range (spec 04.2.2). A node with this range can have loose bound variables at any index, so a user must not skip it by its range.
pub const SATURATED: u32 = (1 << 24) - 1;

/// The flags of a node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Flags(pub u8);

impl Flags {
    /// The node has a free variable.
    pub const HAS_FVAR: u8 = 1;
    /// The node has a level parameter.
    pub const HAS_LEVEL_PARAM: u8 = 2;
    /// The node has a `let`.
    pub const HAS_LET: u8 = 4;
    /// The node has a literal.
    pub const HAS_LIT: u8 = 8;
    /// The node has a projection.
    pub const HAS_PROJ: u8 = 16;
    /// The node has a `lam`, a `pi` or a `let`. A node without it is alpha-equal only to itself, because the store interns it.
    pub const HAS_BINDER: u8 = 32;

    /// True if every flag of `mask` is set.
    pub fn has(self, mask: u8) -> bool {
        self.0 & mask == mask
    }
}

/// The fields of a `lam` or a `pi` node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Binder {
    pub name: NameId,
    pub info: BinderInfo,
    pub dom: ExprId,
    pub body: ExprId,
}

/// The fields of a `let` node. The `nondep` flag of the export has no effect on checking, so the store does not keep it (spec 07.1.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LetNode {
    pub name: NameId,
    pub ty: ExprId,
    pub value: ExprId,
    pub body: ExprId,
}

/// The fields of a `proj` node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProjNode {
    pub struct_name: NameId,
    pub index: u32,
    pub expr: ExprId,
}

/// A literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Literal {
    Nat(NatId),
    Str(StrId),
}

/// An expression node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expr {
    BVar(u32),
    Sort(LevelId),
    Const(NameId, LevelListId),
    App(ExprId, ExprId),
    Lam(Binder),
    Pi(Binder),
    Let(LetNode),
    Lit(Literal),
    Proj(ProjNode),
    /// A free variable: its de Bruijn level and its type (spec 04.4).
    FVar(u32, ExprId),
}

impl Expr {
    /// The kind of the node.
    pub fn kind(&self) -> Kind {
        match self {
            Expr::BVar(_) => Kind::BVar,
            Expr::Sort(_) => Kind::Sort,
            Expr::Const(..) => Kind::Const,
            Expr::App(..) => Kind::App,
            Expr::Lam(_) => Kind::Lam,
            Expr::Pi(_) => Kind::Pi,
            Expr::Let(_) => Kind::Let,
            Expr::Lit(_) => Kind::Lit,
            Expr::Proj(_) => Kind::Proj,
            Expr::FVar(..) => Kind::FVar,
        }
    }
}

/// The node arrays and the table of one tier.
#[derive(Clone, Debug)]
pub(crate) struct Nodes {
    bvar: Vec<u32>,
    sort: Vec<LevelId>,
    cnst: Vec<(NameId, LevelListId)>,
    app: Vec<(ExprId, ExprId)>,
    lam: Vec<Binder>,
    pi: Vec<Binder>,
    let_: Vec<LetNode>,
    lit: Vec<Literal>,
    proj: Vec<ProjNode>,
    fvar: Vec<(u32, ExprId)>,
    sides: [Vec<Side>; KIND_COUNT],
    pub(crate) table: Table,
    // True for the frozen tier. Its arrays only grow, so the measure counts their lengths (see `bytes`).
    frozen: bool,
}

impl Nodes {
    /// New empty node arrays. The scratch tier uses a table with epochs, so `clear` is O(1) for the table.
    pub(crate) fn new(use_epochs: bool) -> Nodes {
        Nodes {
            bvar: Vec::new(),
            sort: Vec::new(),
            cnst: Vec::new(),
            app: Vec::new(),
            lam: Vec::new(),
            pi: Vec::new(),
            let_: Vec::new(),
            lit: Vec::new(),
            proj: Vec::new(),
            fvar: Vec::new(),
            sides: [
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            ],
            table: frozen_table(Table::new(use_epochs), !use_epochs),
            frozen: !use_epochs,
        }
    }

    /// Removes every node. The arrays keep their capacity, so the next declaration does not allocate again.
    pub(crate) fn clear(&mut self) {
        self.bvar.truncate(0);
        self.sort.truncate(0);
        self.cnst.truncate(0);
        self.app.truncate(0);
        self.lam.truncate(0);
        self.pi.truncate(0);
        self.let_.truncate(0);
        self.lit.truncate(0);
        self.proj.truncate(0);
        self.fvar.truncate(0);
        let mut k = 0;
        while k < KIND_COUNT {
            self.sides[k].truncate(0);
            k += 1;
        }
        self.table.clear();
    }

    #[inline(always)]
    fn get(&self, kind: Kind, i: usize) -> Expr {
        match kind {
            Kind::BVar => Expr::BVar(self.bvar[i]),
            Kind::Sort => Expr::Sort(self.sort[i]),
            Kind::Const => Expr::Const(self.cnst[i].0, self.cnst[i].1),
            Kind::App => Expr::App(self.app[i].0, self.app[i].1),
            Kind::Lam => Expr::Lam(self.lam[i]),
            Kind::Pi => Expr::Pi(self.pi[i]),
            Kind::Let => Expr::Let(self.let_[i]),
            Kind::Lit => Expr::Lit(self.lit[i]),
            Kind::Proj => Expr::Proj(self.proj[i]),
            Kind::FVar => Expr::FVar(self.fvar[i].0, self.fvar[i].1),
        }
    }

    /// The node of the handle `x` (spec perf/17.3). The `match` is on the code field, so the arms of the kinds use the index field with no change. The position of the node in the arrays is its index (`ExprId::index`) less `o`.
    #[inline(always)]
    fn get_id(&self, x: Raw, o: usize) -> Expr {
        let i = (x & (MAX_INDEX - 1)) as usize;
        let c = low((x >> INDEX_BITS) & 0xf);
        match c {
            0 => Expr::BVar(self.bvar[i - o]),
            1 => Expr::Sort(self.sort[i - o]),
            2 => Expr::Const(self.cnst[i - o].0, self.cnst[i - o].1),
            3 => Expr::App(self.app[i - o].0, self.app[i - o].1),
            4 => Expr::Lam(self.lam[i - o]),
            5 => Expr::Pi(self.pi[i - o]),
            6 => Expr::Let(self.let_[i - o]),
            7 => Expr::Lit(self.lit[i - o]),
            8 => Expr::Proj(self.proj[i - o]),
            9 => Expr::FVar(self.fvar[i - o].0, self.fvar[i - o].1),
            _ => {
                let j = i + (((c - APP_CODE + 1) as usize) << INDEX_BITS) - o;
                Expr::App(self.app[j].0, self.app[j].1)
            }
        }
    }

    /// The side record of the handle `x`, with a `match` on the code field as in `get_id`.
    #[inline(always)]
    fn side_id(&self, x: Raw, o: usize) -> Side {
        let i = (x & (MAX_INDEX - 1)) as usize;
        let c = low((x >> INDEX_BITS) & 0xf);
        if c >= APP_CODE {
            self.sides[Kind::App as usize][i + (((c - APP_CODE + 1) as usize) << INDEX_BITS) - o]
        } else {
            self.sides[c as usize][i - o]
        }
    }

    fn push(&mut self, node: Expr) {
        match node {
            Expr::BVar(i) => self.bvar.push(i),
            Expr::Sort(l) => self.sort.push(l),
            Expr::Const(n, ls) => self.cnst.push((n, ls)),
            Expr::App(f, a) => self.app.push((f, a)),
            Expr::Lam(b) => self.lam.push(b),
            Expr::Pi(b) => self.pi.push(b),
            Expr::Let(l) => self.let_.push(l),
            Expr::Lit(l) => self.lit.push(l),
            Expr::Proj(p) => self.proj.push(p),
            Expr::FVar(l, t) => self.fvar.push((l, t)),
        }
    }

    fn count(&self, kind: Kind) -> usize {
        self.sides[kind as usize].len()
    }

    /// The number of nodes of each kind.
    pub(crate) fn counts(&self) -> [usize; KIND_COUNT] {
        let mut c = [0; KIND_COUNT];
        let mut k = 0;
        while k < KIND_COUNT {
            c[k] = self.sides[k].len();
            k += 1;
        }
        c
    }

    /// The bytes of the node arrays and the side records. The measure of the frozen tier counts the lengths of the arrays, and the measure of the scratch tier counts their capacities (spec perf/16.3). The frozen arrays only grow, and the part of a large array after its length is not written, so that part is not in the resident memory. The scratch arrays are used again after `clear`, so their pages stay in the resident memory.
    pub(crate) fn bytes(&self) -> usize {
        let mut sides = 0;
        let mut k = 0;
        while k < KIND_COUNT {
            sides += self.room(self.sides[k].len(), self.sides[k].capacity()) * 8;
            k += 1;
        }
        sides
            + self.room(self.bvar.len(), self.bvar.capacity()) * 4
            + self.room(self.sort.len(), self.sort.capacity()) * 4
            + self.room(self.cnst.len(), self.cnst.capacity()) * 8
            + self.room(self.app.len(), self.app.capacity()) * 8
            + self.room(self.lam.len(), self.lam.capacity()) * 16
            + self.room(self.pi.len(), self.pi.capacity()) * 16
            + self.room(self.let_.len(), self.let_.capacity()) * 16
            + self.room(self.lit.len(), self.lit.capacity()) * 8
            + self.room(self.proj.len(), self.proj.capacity()) * 12
            + self.room(self.fvar.len(), self.fvar.capacity()) * 8
    }

    /// The count of elements of an array that the measure of `bytes` uses: the length in the frozen tier, and the capacity in the scratch tier.
    fn room(&self, len: usize, capacity: usize) -> usize {
        if self.frozen { len } else { capacity }
    }
}

const NAT_SEED: u32 = 0x4e41_5421;

/// The hash seed of each kind.
fn seed(kind: Kind) -> u32 {
    match kind {
        Kind::BVar => 0x0b0a_0001,
        Kind::Sort => 0x0b0a_0002,
        Kind::Const => 0x0b0a_0003,
        Kind::App => 0x0b0a_0004,
        Kind::Lam => 0x0b0a_0005,
        Kind::Pi => 0x0b0a_0006,
        Kind::Let => 0x0b0a_0007,
        Kind::Lit => 0x0b0a_0008,
        Kind::Proj => 0x0b0a_0009,
        Kind::FVar => 0x0b0a_000a,
    }
}

/// `r + 1`, saturated.
fn range_succ(r: u32) -> u32 {
    if r >= SATURATED - 1 { SATURATED } else { r + 1 }
}

/// The range of a body under one binder: `r - 1`, but a saturated range stays saturated.
fn range_under(r: u32) -> u32 {
    if r == SATURATED || r == 0 { r } else { r - 1 }
}

fn max32(a: u32, b: u32) -> u32 {
    if a > b { a } else { b }
}

fn pack(range: u32, flags: u8) -> u32 {
    range | (flags as u32) << 24
}

/// True if a field of the node is a scratch handle.
fn has_scratch_field(node: Expr) -> bool {
    match node {
        Expr::App(f, a) => f.tier() == Tier::Scratch || a.tier() == Tier::Scratch,
        Expr::Lam(b) => b.dom.tier() == Tier::Scratch || b.body.tier() == Tier::Scratch,
        Expr::Pi(b) => b.dom.tier() == Tier::Scratch || b.body.tier() == Tier::Scratch,
        Expr::Let(l) => {
            l.ty.tier() == Tier::Scratch
                || l.value.tier() == Tier::Scratch
                || l.body.tier() == Tier::Scratch
        }
        Expr::Proj(p) => p.expr.tier() == Tier::Scratch,
        Expr::FVar(_, t) => t.tier() == Tier::Scratch,
        _ => false,
    }
}

/// The counts of the walks of `probe` (spec perf/05.5).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ProbeStats {
    /// The calls of `probe`.
    pub walks: u64,
    /// The slots that the walks read, with the last slot of each walk.
    pub slots: u64,
    /// The comparisons of a full node, after the hash and the kind of a slot matched.
    pub compares: u64,
    /// The walks that found the node.
    pub hits: u64,
}

/// The walk for a node in the table of one tier. A handle of the table of kind `node.kind()` has an index `off` more than its position in the arrays (see `push_node`). The result is (found, value, position): the value is the handle if found is true, and the position is the free slot where the walk stopped if found is false. The walk adds its counts to `stats`.
fn probe(
    nodes: &Nodes,
    node: Expr,
    h: u32,
    off: usize,
    stats: &mut ProbeStats,
) -> (bool, Raw, usize) {
    let kind = node.kind();
    let mut pos = nodes.table.start(h);
    // `ExprId(0)` is a valid handle (bound variable node 0), so a flag says if the walk found the node.
    let mut hit = false;
    let mut found: Raw = 0;
    let mut walking = true;
    let mut slots: u64 = 0;
    let mut compares: u64 = 0;
    while walking {
        slots += 1;
        match nodes.table.get(pos) {
            Probe::Free => walking = false,
            Probe::Full(hh, v) => {
                let id = ExprId(v);
                let same_hash = hh == h && id.kind() == kind;
                if same_hash {
                    compares += 1;
                }
                if same_hash && nodes.get(kind, id.index() - off) == node {
                    hit = true;
                    found = v;
                    walking = false;
                } else {
                    pos = nodes.table.next(pos);
                }
            }
        }
    }
    stats.walks += 1;
    stats.slots += slots;
    stats.compares += compares;
    if hit {
        stats.hits += 1;
    }
    (hit, found, pos)
}

/// `probe` for the binder node `b` of the kind `kind` (`Lam` or `Pi`) in the frozen table of a store with no base, for the parse (spec perf/05.11). The table has no epochs, so a slot is free if its value is `Raw::MAX`. A node of these kinds has no blocks, so a slot of the node has the code of `kind`. The walk visits the same slots as `probe` and adds the same counts to `stats`.
fn probe_binder(
    nodes: &Nodes,
    kind: Kind,
    b: Binder,
    h: u32,
    stats: &mut ProbeStats,
) -> (bool, Raw, usize) {
    let mut pos = nodes.table.start(h);
    let mut hit = false;
    let mut found: Raw = 0;
    let mut walking = true;
    let mut slots: u64 = 0;
    let mut compares: u64 = 0;
    let lam = matches!(kind, Kind::Lam);
    while walking {
        slots += 1;
        let (hh, v) = nodes.table.plain_slot(pos);
        if v == Raw::MAX {
            walking = false;
        } else {
            let c = low((v >> INDEX_BITS) & 0xf);
            let same_hash = hh == h && c == kind as u32;
            let mut same = false;
            if same_hash {
                compares += 1;
                let j = ExprId(v).index();
                same = if lam {
                    nodes.lam[j] == b
                } else {
                    nodes.pi[j] == b
                };
            }
            if same {
                hit = true;
                found = v;
                walking = false;
            } else {
                pos = nodes.table.next(pos);
            }
        }
    }
    stats.walks += 1;
    stats.slots += slots;
    stats.compares += compares;
    if hit {
        stats.hits += 1;
    }
    (hit, found, pos)
}

/// `probe` for the node `App(f, a)` in the frozen table of a store with no base, for the parse (spec perf/05.10). The table has no epochs, so a slot is free if its value is `Raw::MAX`. A slot of the node has the code of `App` or of a block of `App`, and its pair of fields. The walk visits the same slots as `probe` and adds the same counts to `stats`.
fn probe_app(
    nodes: &Nodes,
    f: ExprId,
    a: ExprId,
    h: u32,
    stats: &mut ProbeStats,
) -> (bool, Raw, usize) {
    let mut pos = nodes.table.start(h);
    let mut hit = false;
    let mut found: Raw = 0;
    let mut walking = true;
    let mut slots: u64 = 0;
    let mut compares: u64 = 0;
    while walking {
        slots += 1;
        let (hh, v) = nodes.table.plain_slot(pos);
        if v == Raw::MAX {
            walking = false;
        } else {
            let c = low((v >> INDEX_BITS) & 0xf);
            let same_hash = hh == h && (c == Kind::App as u32 || c >= APP_CODE);
            let mut same = false;
            if same_hash {
                compares += 1;
                let j = ExprId(v).index();
                same = nodes.app[j] == (f, a);
            }
            if same {
                hit = true;
                found = v;
                walking = false;
            } else {
                pos = nodes.table.next(pos);
            }
        }
    }
    stats.walks += 1;
    stats.slots += slots;
    stats.compares += compares;
    if hit {
        stats.hits += 1;
    }
    (hit, found, pos)
}

/// The number of index bits of `AppMemo`. The cache has 2^16 slots of 16 bytes with 32-bit ids (1 MiB), so it stays in the second level of the processor cache. On the Init export, engine R uses 186.7 G instructions with 2^12 slots, 184.6 G with 2^14 slots and 182.4 G with 2^16 slots.
const APP_MEMO_BITS: u32 = 16;

#[derive(Clone, Copy, Debug)]
struct AppSlot {
    epoch: u32,
    f: Raw,
    a: Raw,
    v: Raw,
}

/// A front cache of `mk_app` with one slot for each hash of the pair of fields. A hit gives the handle of `App(f, a)` without a walk of the tables of the two tiers.
///
/// A slot keeps the full key, so a hit is correct. A handle in the cache stays valid while the tiers do not change in a way that gives a term a new handle. So `clear_scratch` and each change of `set_scratch` start a new epoch, and the cache is empty after them. With this rule a term has one handle, also when it is in the cache.
#[derive(Clone, Debug)]
pub(crate) struct AppMemo {
    slots: Vec<AppSlot>,
    epoch: u32,
}

impl AppMemo {
    pub(crate) fn new() -> AppMemo {
        AppMemo {
            slots: Vec::new(),
            epoch: 1,
        }
    }

    #[inline(always)]
    fn pos(f: Raw, a: Raw) -> usize {
        (hash::finish(hash::mix_raw(hash::mix_raw(seed(Kind::App), f), a)) as usize)
            & ((1usize << APP_MEMO_BITS) - 1)
    }

    #[inline]
    fn get(&self, f: Raw, a: Raw) -> Option<Raw> {
        match self.slots.get(AppMemo::pos(f, a)) {
            Some(s) if s.epoch == self.epoch && s.f == f && s.a == a => Some(s.v),
            _ => None,
        }
    }

    /// True if the slots are allocated.
    fn ready(&self) -> bool {
        !self.slots.is_empty()
    }

    /// Allocates the slots.
    fn alloc(&mut self) {
        let n = 1usize << APP_MEMO_BITS;
        self.slots = Vec::with_capacity(n);
        while self.slots.len() < n {
            self.slots.push(AppSlot {
                epoch: 0,
                f: 0,
                a: 0,
                v: 0,
            });
        }
    }

    /// The bytes that `alloc` adds.
    fn alloc_bytes() -> usize {
        (1usize << APP_MEMO_BITS) * core::mem::size_of::<AppSlot>()
    }

    /// Puts `v` in the slot of the pair. The slots must be allocated.
    #[inline]
    fn put(&mut self, f: Raw, a: Raw, v: Raw) {
        let epoch = self.epoch;
        self.slots[AppMemo::pos(f, a)] = AppSlot { epoch, f, a, v };
    }

    /// Makes the cache empty in O(1), except once in 2^32 calls, when it writes each slot.
    pub(crate) fn clear(&mut self) {
        if self.epoch < u32::MAX {
            self.epoch += 1;
        } else {
            let mut i = 0;
            while i < self.slots.len() {
                self.slots[i].epoch = 0;
                i += 1;
            }
            self.epoch = 1;
        }
    }

    pub(crate) fn bytes(&self) -> usize {
        self.slots.capacity() * core::mem::size_of::<AppSlot>()
    }
}

impl Nodes {
    /// The bytes that the next node of `kind` adds when it makes the arrays or the table grow, or 0 if nothing grows. In the scratch tier, the arrays of one kind grow to about twice their size, so the estimate adds the current size of these arrays once more: the side records of 8 bytes and at most 16 bytes for a node. In the frozen tier, the measure counts the lengths of the arrays, so the growth of an array adds nothing (see `bytes`). The table doubles and writes each slot, so the estimate adds its current size in the two tiers. A dense frozen table takes a higher load before it doubles, so the estimate is then the bytes of the new node.
    pub(crate) fn growth(&self, kind: Kind) -> usize {
        let sides = &self.sides[kind as usize];
        let mut extra: usize = 0;
        if !self.frozen && sides.len() >= sides.capacity() {
            extra = sides.capacity().saturating_mul(24);
        }
        if self.table.grows_with(self.table.len() + 1) {
            extra = extra.saturating_add(self.table.bytes());
        } else if self.frozen && self.table.is_dense() {
            // The table is dense only near the budget, so each node then counts its own bytes and its side record (spec perf/17.6).
            extra = node_bytes(kind) + 8;
        }
        extra
    }
}

/// `t` in the wide mode if it is the table of the frozen tier. A frozen table only grows, so a doubling of a large table holds the old slots and the new slots at the same time, and the load of 3/4 keeps more nodes before that step (spec perf/20.5.2). On Mathlib, the 72.9 M frozen nodes then stay in 2^27 slots, and not in 2^28.
fn frozen_table(mut t: Table, frozen: bool) -> Table {
    if frozen {
        t.set_wide();
    }
    t
}

/// The bytes of one node of `kind` in its array, without the side record (see `Nodes::bytes`).
fn node_bytes(kind: Kind) -> usize {
    match kind {
        Kind::BVar | Kind::Sort => 4,
        Kind::Lam => 16,
        Kind::Pi => 16,
        Kind::Let => 16,
        Kind::Proj => 12,
        _ => 8,
    }
}

/// The largest count of nodes that `Store::reserve_exprs` makes room for. A larger estimate is not a real export of today, and the room stays below 4 GiB of slots.
const MAX_RESERVE: usize = 1 << 28;

impl<B: Base> Store<B> {
    /// Makes room in the table of the frozen expressions for at least `n` nodes, so the table does not grow while a parse adds them. A reader calls it before the parse, with an estimate from the size of the input. The call does nothing if the table has a node, if the table already has the room, if `n` is more than `MAX_RESERVE`, or if the room would put the store over its budget. So the call changes the memory of the store and never changes the nodes.
    pub fn reserve_exprs(&mut self, n: usize) {
        if n <= MAX_RESERVE && self.exprs.table.len() == 0 {
            let want = 2 * n + 1;
            if self.exprs.table.capacity() < want {
                let extra = Table::bytes_for(want, false) - self.exprs.table.bytes();
                if !self.over_budget(extra) {
                    self.exprs.table = frozen_table(Table::with_capacity(want, false), true);
                }
            }
        }
    }

    /// True if a new node of `kind` in the tier of the next nodes does not make the store go over its budget. A caller that can do without the node, as the session does with a copy into the frozen tier, asks first, so the store does not become full.
    pub fn room_for(&mut self, kind: Kind) -> bool {
        let tier = if self.use_scratch {
            Tier::Scratch
        } else {
            self.fit_frozen_table();
            Tier::Frozen
        };
        !self.grow_over_budget(tier, kind)
    }

    /// Puts the frozen table in the dense mode if the next node makes it double, or makes its load go above 1/2, and the doubling puts the store over its budget (spec perf/17.6). Then the table takes a load of up to 7/8 (the wide frozen table) before the store is full.
    fn fit_frozen_table(&mut self) {
        let t = &self.exprs.table;
        if self.max_bytes != usize::MAX
            && !t.is_dense()
            && (t.grows_with(t.len() + 1) || t.crosses_half(t.len() + 1))
            && self.over_budget(t.bytes())
        {
            self.exprs.table.set_dense();
        }
    }

    /// True if the next node of `kind` in `tier` makes the arrays or the table of the tier grow, and the store would then be over its budget.
    ///
    /// A full store gives the handle of the first frozen node of the kind (see `intern_expr`). So while the frozen array of the kind is empty, the budget does not stop a new node, and the handle is always valid. The checker also compares its memory with the budget, so this gap does not let the memory grow with no limit.
    fn grow_over_budget(&self, tier: Tier, kind: Kind) -> bool {
        if self.max_bytes == usize::MAX || self.exprs.sides[kind as usize].is_empty() {
            return false;
        }
        let extra = match tier {
            Tier::Frozen => self.exprs.growth(kind),
            Tier::Scratch => self.scratch.growth(kind),
        };
        extra != 0 && self.over_budget(extra)
    }
}

/// The code field of the handle `e`: the kind, or one of the 7 codes of `App`. It is less than 16, so it is a valid position in `Store::soff`.
#[inline(always)]
fn code(e: ExprId) -> usize {
    ((e.0 >> INDEX_BITS) & 0xf) as usize
}

/// Adds a node that is not in the table to the arrays of one tier, at the free slot `pos` of the walk. The index of the new handle is `off` more than its position in the arrays, where `off` is the number of frozen nodes of the kind in the base. The result is None if the array of the kind is full.
fn push_node(
    nodes: &mut Nodes,
    tier: Tier,
    node: Expr,
    h: u32,
    info: u32,
    pos: usize,
    off: usize,
) -> Option<ExprId> {
    let kind = node.kind();
    if off + nodes.count(kind) >= max_index(kind) {
        None
    } else {
        let id = ExprId::new(tier, kind, (off + nodes.count(kind)) as Raw);
        nodes.push(node);
        nodes.sides[kind as usize].push(Side { hash: h, info });
        nodes.table.put(pos, h, id.0);
        Some(id)
    }
}

impl Store {
    /// The frozen node with the index `i` of the kind `k`. A worker store with this store as its base reads it (spec perf/13.2).
    #[inline(always)]
    pub fn frozen_node(&self, k: Kind, i: usize) -> Expr {
        self.exprs.get(k, i)
    }

    /// The side record of the frozen node with the index `i` of the kind with the number `k`.
    #[inline(always)]
    pub fn frozen_side(&self, k: usize, i: usize) -> Side {
        self.exprs.sides[k][i]
    }

    /// Looks for `node` with the hash `h` in the frozen table. The result is true and the handle if the frozen tier has the node.
    #[inline]
    pub fn frozen_find(&self, node: Expr, h: u32, stats: &mut ProbeStats) -> (bool, Raw) {
        let (hit, found, _) = probe(&self.exprs, node, h, 0, stats);
        (hit, found)
    }

    /// The number of frozen nodes of each kind.
    pub fn frozen_counts(&self) -> [usize; KIND_COUNT] {
        self.exprs.counts()
    }
}

impl<B: Base> Store<B> {
    /// The node of an expression.
    #[inline(always)]
    pub fn node(&self, e: ExprId) -> Expr {
        match e.tier() {
            Tier::Frozen => {
                if self.base.shared() {
                    let (k, i) = (e.kind(), e.index());
                    let n = self.blen[k as usize];
                    if i < n {
                        self.base.base_node(k, i)
                    } else {
                        self.exprs.get(k, i - n)
                    }
                } else {
                    self.exprs.get_id(e.0, 0)
                }
            }
            Tier::Scratch => self.scratch.get_id(e.0, self.soff[code(e)]),
        }
    }

    /// The side record of an expression.
    #[inline(always)]
    pub fn side(&self, e: ExprId) -> Side {
        match e.tier() {
            Tier::Frozen => {
                if self.base.shared() {
                    let (k, i) = (e.kind() as usize, e.index());
                    let n = self.blen[k];
                    if i < n {
                        self.base.base_side(k, i)
                    } else {
                        self.exprs.sides[k][i - n]
                    }
                } else {
                    self.exprs.side_id(e.0, 0)
                }
            }
            Tier::Scratch => self.scratch.side_id(e.0, self.soff[code(e)]),
        }
    }

    /// Puts the nodes that the next `mk_*` calls make in the scratch tier if `on` is true (spec 04.8). A node that is already in the frozen tier keeps its frozen handle. So a term has one handle while the frozen tier does not change.
    pub fn set_scratch(&mut self, on: bool) {
        if on != self.use_scratch {
            self.app_memo.clear();
        }
        self.use_scratch = on;
    }

    /// True if new nodes go to the scratch tier.
    pub fn uses_scratch(&self) -> bool {
        self.use_scratch
    }

    /// Removes every scratch node and puts new nodes in the frozen tier again. After this call a scratch handle is not valid.
    ///
    /// The next scratch nodes get new indices, after the indices of the removed nodes. Thus a cache that keeps a scratch handle across declarations does not find a different term with the same handle (spec perf/19.9). When the first index of a kind is more than half of the indices of the kind, the indices of all kinds start again at 0 and `scratch_gen` changes. A cache that keeps scratch handles must then remove them.
    pub fn clear_scratch(&mut self) {
        let mut wrap = false;
        let mut k = 0;
        while k < KIND_COUNT {
            let n = self.soff[k] + self.scratch.sides[k].len();
            let top = if k == Kind::App as usize {
                max_index(Kind::App)
            } else {
                MAX_INDEX as usize
            };
            self.soff[k] = n;
            wrap = wrap || n > top / 2;
            k += 1;
        }
        if wrap {
            self.soff = [0; 16];
            self.scratch_gen = self.scratch_gen.wrapping_add(1);
        }
        // The other codes of `App` have the offset of `App`.
        k = APP_CODE as usize;
        while k < 16 {
            self.soff[k] = self.soff[Kind::App as usize];
            k += 1;
        }
        self.scratch.clear();
        self.app_memo.clear();
        self.use_scratch = false;
    }

    /// The number of times that the scratch indices started again at 0 (see `clear_scratch`). While it does not change, two scratch nodes of different declarations have different handles.
    pub fn scratch_gen(&self) -> u32 {
        self.scratch_gen
    }

    /// The number of scratch nodes of all kinds.
    pub fn scratch_total(&self) -> usize {
        let mut n = 0;
        let mut k = 0;
        while k < KIND_COUNT {
            n += self.scratch.sides[k].len();
            k += 1;
        }
        n
    }

    /// The structural hash of an expression.
    #[inline]
    pub fn hash(&self, e: ExprId) -> u32 {
        self.side(e).hash
    }

    /// The loose bound variable range: every loose bound variable of the term has an index below it. It is `SATURATED` if it does not fit in 24 bits.
    #[inline]
    pub fn loose_range(&self, e: ExprId) -> u32 {
        self.side(e).info & SATURATED
    }

    /// True if the term has no loose bound variable.
    #[inline]
    pub fn is_closed(&self, e: ExprId) -> bool {
        self.loose_range(e) == 0
    }

    /// The flags of an expression.
    #[inline]
    pub fn flags(&self, e: ExprId) -> Flags {
        Flags((self.side(e).info >> 24) as u8)
    }

    /// The number of expression nodes of a kind.
    pub fn expr_count(&self, kind: Kind) -> usize {
        self.base_count(kind as usize) + self.exprs.count(kind)
    }

    /// The number of frozen nodes of the kind with the number `k` in the base, or 0 if the store has no base.
    #[inline(always)]
    fn base_count(&self, k: usize) -> usize {
        if self.base.shared() { self.blen[k] } else { 0 }
    }

    /// The number of frozen expression nodes of the kind with the number `k`, or 0 if there is no such kind.
    pub fn kind_count(&self, k: usize) -> usize {
        if k < KIND_COUNT {
            self.base_count(k) + self.exprs.sides[k].len()
        } else {
            0
        }
    }

    /// The number of expression nodes of all kinds.
    pub fn expr_total(&self) -> usize {
        let mut n = 0;
        let mut k = 0;
        while k < KIND_COUNT {
            n += self.base_count(k) + self.exprs.sides[k].len();
            k += 1;
        }
        n
    }

    fn intern_expr(&mut self, node: Expr, h: u32, info: u32) -> ExprId {
        self.interns += 1;
        // A frozen node has only frozen fields, so a node with a scratch field is not in the frozen tier.
        let scratch_field = has_scratch_field(node);
        let mut fpos: usize = 0;
        let off = self.base_count(node.kind() as usize);
        if !scratch_field {
            if self.base.shared() {
                let (hit, found) = self.base.base_find(node, h, &mut self.probes);
                if hit {
                    return ExprId(found);
                }
            }
            // In the scratch tier a worker needs the walk of its own frozen table only for a hit, so the walk is not done while that table is empty.
            if !(self.use_scratch && self.exprs.table.is_empty()) {
                let (hit, found, pos) = probe(&self.exprs, node, h, off, &mut self.probes);
                if hit {
                    return ExprId(found);
                }
                fpos = pos;
            }
        }
        let r = if !self.use_scratch {
            self.fit_frozen_table();
            if self.grow_over_budget(Tier::Frozen, node.kind()) {
                None
            } else {
                push_node(&mut self.exprs, Tier::Frozen, node, h, info, fpos, off)
            }
        } else {
            let so = self.soff[node.kind() as usize];
            let (hit, found, pos) = probe(&self.scratch, node, h, so, &mut self.probes);
            if hit {
                return ExprId(found);
            }
            if self.grow_over_budget(Tier::Scratch, node.kind()) {
                None
            } else {
                push_node(&mut self.scratch, Tier::Scratch, node, h, info, pos, so)
            }
        };
        match r {
            Some(id) => id,
            None => self.mark_full(node.kind()),
        }
    }

    /// Marks the store full after a node of `kind` did not fit, and gives the handle of the first frozen node of the kind (see `grow_over_budget`).
    fn mark_full(&mut self, kind: Kind) -> ExprId {
        if !self.full {
            self.full_need = if self.use_scratch {
                self.scratch.growth(kind)
            } else {
                self.exprs.growth(kind)
            };
        }
        self.full = true;
        ExprId::new(Tier::Frozen, kind, 0)
    }

    /// The bound variable with de Bruijn index `i`.
    pub fn mk_bvar(&mut self, i: u32) -> ExprId {
        let h = hash::finish(hash::mix(seed(Kind::BVar), i));
        self.intern_expr(Expr::BVar(i), h, pack(range_succ(i), 0))
    }

    /// `Sort l`.
    pub fn mk_sort(&mut self, l: LevelId) -> ExprId {
        let h = hash::finish(hash::mix(seed(Kind::Sort), self.level_hash(l)));
        let f = if self.level_has_param(l) {
            Flags::HAS_LEVEL_PARAM
        } else {
            0
        };
        self.intern_expr(Expr::Sort(l), h, pack(0, f))
    }

    /// The constant `n` with the level arguments `ls`.
    pub fn mk_const(&mut self, n: NameId, ls: LevelListId) -> ExprId {
        let h = hash::mix(
            hash::mix(seed(Kind::Const), self.name_hash(n)),
            self.level_list_hash(ls),
        );
        let f = if self.level_list_has_param(ls) {
            Flags::HAS_LEVEL_PARAM
        } else {
            0
        };
        self.intern_expr(Expr::Const(n, ls), hash::finish(h), pack(0, f))
    }

    /// The application `f a`.
    pub fn mk_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        if let Some(v) = self.app_memo.get(f.0, a.0) {
            self.interns += 1;
            return ExprId(v);
        }
        let sf = self.side(f);
        let sa = self.side(a);
        let h = hash::mix(hash::mix(seed(Kind::App), sf.hash), sa.hash);
        let range = max32(sf.info & SATURATED, sa.info & SATURATED);
        let flags = ((sf.info | sa.info) >> 24) as u8;
        let r = self.intern_expr(Expr::App(f, a), hash::finish(h), pack(range, flags));
        if !self.full && (self.app_memo.ready() || self.app_memo_fits()) {
            self.app_memo.put(f.0, a.0, r.0);
        }
        r
    }

    /// `App(f, a)` without the front cache. The parse uses it: lean4export gives each node once, so the front cache would miss on each line.
    pub fn mk_app_once(&mut self, f: ExprId, a: ExprId) -> ExprId {
        let sf = self.side(f);
        let sa = self.side(a);
        let h = hash::mix(hash::mix(seed(Kind::App), sf.hash), sa.hash);
        let range = max32(sf.info & SATURATED, sa.info & SATURATED);
        let flags = ((sf.info | sa.info) >> 24) as u8;
        self.intern_expr(Expr::App(f, a), hash::finish(h), pack(range, flags))
    }

    /// True if the store is in the state of the short paths of the parse (spec perf/05.10): no base, new nodes in the frozen tier, a table with no epochs, and a next node that does not make the table grow or cross a load of 1/2 in a table that is not dense. In this state `fit_frozen_table` and `grow_over_budget` do nothing.
    #[inline(always)]
    fn parse_short(&self) -> bool {
        let t = &self.exprs.table;
        let n = t.len() + 1;
        !self.use_scratch
            && !self.base.shared()
            && !t.has_epochs()
            && !t.grows_with(n)
            && !t.crosses_half(n)
            && !t.is_dense()
    }

    /// `mk_app_once` for the parse (spec perf/05.10). The short path is for a store with no base, with new nodes in the frozen tier and frozen fields, when the next node does not make the frozen table grow or cross a load of 1/2, and the table is not dense. Then `fit_frozen_table` and `grow_over_budget` do nothing, so the short path does not call them, and the walk is `probe_app`. In each other case, this is `mk_app_once`. The two paths give the same handle and the same state of the store.
    pub fn mk_app_parse(&mut self, f: ExprId, a: ExprId) -> ExprId {
        let short = self.parse_short() && f.tier() == Tier::Frozen && a.tier() == Tier::Frozen;
        if short {
            let sf = self.exprs.side_id(f.0, 0);
            let sa = self.exprs.side_id(a.0, 0);
            let h = hash::finish(hash::mix(hash::mix(seed(Kind::App), sf.hash), sa.hash));
            let range = max32(sf.info & SATURATED, sa.info & SATURATED);
            let flags = ((sf.info | sa.info) >> 24) as u8;
            self.interns += 1;
            let (hit, found, pos) = probe_app(&self.exprs, f, a, h, &mut self.probes);
            if hit {
                ExprId(found)
            } else {
                let k = Kind::App as usize;
                let c = self.exprs.sides[k].len();
                if c >= max_index(Kind::App) {
                    self.mark_full(Kind::App)
                } else {
                    // This is `push_node` for one kind and with no base: the same arrays get the same values.
                    let id = ExprId::new(Tier::Frozen, Kind::App, c as Raw);
                    self.exprs.app.push((f, a));
                    self.exprs.sides[k].push(Side {
                        hash: h,
                        info: pack(range, flags),
                    });
                    self.exprs.table.put_plain(pos, h, id.0);
                    id
                }
            }
        } else {
            self.mk_app_once(f, a)
        }
    }

    /// Allocates the front cache of `mk_app` if it fits in the memory budget, and gives true if the cache is ready. The cache is only a speed-up, so with a small budget the store works without it.
    #[inline(never)]
    fn app_memo_fits(&mut self) -> bool {
        let fits = self.max_bytes == usize::MAX
            || self.memory().total().saturating_add(AppMemo::alloc_bytes()) <= self.max_bytes;
        if fits {
            self.app_memo.alloc();
        }
        fits
    }

    /// The application of `f` to each argument, from the first to the last.
    pub fn mk_apps(&mut self, f: ExprId, args: &[ExprId]) -> ExprId {
        let mut e = f;
        let mut i = 0;
        while i < args.len() {
            e = self.mk_app(e, args[i]);
            i += 1;
        }
        e
    }

    fn binder_side(&self, kind: Kind, b: Binder) -> (u32, u32) {
        let sd = self.side(b.dom);
        let sb = self.side(b.body);
        // The hash does not mix the binder name or the binder info, as in Lean. So alpha-equivalent terms have equal hashes (see the module documentation).
        let h = hash::mix(hash::mix(seed(kind), sd.hash), sb.hash);
        let range = max32(sd.info & SATURATED, range_under(sb.info & SATURATED));
        let flags = ((sd.info | sb.info) >> 24) as u8 | Flags::HAS_BINDER;
        (hash::finish(h), pack(range, flags))
    }

    /// `fun (name : dom) => body`.
    pub fn mk_lam(&mut self, name: NameId, info: BinderInfo, dom: ExprId, body: ExprId) -> ExprId {
        let b = Binder {
            name,
            info,
            dom,
            body,
        };
        let (h, i) = self.binder_side(Kind::Lam, b);
        self.intern_expr(Expr::Lam(b), h, i)
    }

    /// `(name : dom) -> body`.
    pub fn mk_pi(&mut self, name: NameId, info: BinderInfo, dom: ExprId, body: ExprId) -> ExprId {
        let b = Binder {
            name,
            info,
            dom,
            body,
        };
        let (h, i) = self.binder_side(Kind::Pi, b);
        self.intern_expr(Expr::Pi(b), h, i)
    }

    /// `mk_lam` (if `lam`) or `mk_pi` for the parse (spec perf/05.11). In the state of `parse_short` and with frozen fields, the walk is `probe_binder` and the new node goes into the arrays and into the table directly, as in `mk_app_parse`. In each other case, this is `mk_lam` or `mk_pi`. The two paths give the same handle and the same state of the store.
    pub fn mk_binder_parse(
        &mut self,
        lam: bool,
        name: NameId,
        info: BinderInfo,
        dom: ExprId,
        body: ExprId,
    ) -> ExprId {
        let short = self.parse_short() && dom.tier() == Tier::Frozen && body.tier() == Tier::Frozen;
        if short {
            let kind = if lam { Kind::Lam } else { Kind::Pi };
            let b = Binder {
                name,
                info,
                dom,
                body,
            };
            let sd = self.exprs.side_id(dom.0, 0);
            let sb = self.exprs.side_id(body.0, 0);
            // The same hash and the same side record as `binder_side`.
            let h = hash::finish(hash::mix(hash::mix(seed(kind), sd.hash), sb.hash));
            let range = max32(sd.info & SATURATED, range_under(sb.info & SATURATED));
            let flags = ((sd.info | sb.info) >> 24) as u8 | Flags::HAS_BINDER;
            self.interns += 1;
            let (hit, found, pos) = probe_binder(&self.exprs, kind, b, h, &mut self.probes);
            if hit {
                ExprId(found)
            } else {
                let k = kind as usize;
                let c = self.exprs.sides[k].len();
                if c >= max_index(kind) {
                    self.mark_full(kind)
                } else {
                    // This is `push_node` for one kind and with no base.
                    let id = ExprId::new(Tier::Frozen, kind, c as Raw);
                    if lam {
                        self.exprs.lam.push(b);
                    } else {
                        self.exprs.pi.push(b);
                    }
                    self.exprs.sides[k].push(Side {
                        hash: h,
                        info: pack(range, flags),
                    });
                    self.exprs.table.put_plain(pos, h, id.0);
                    id
                }
            }
        } else if lam {
            self.mk_lam(name, info, dom, body)
        } else {
            self.mk_pi(name, info, dom, body)
        }
    }

    /// `let name : ty := value; body`.
    pub fn mk_let(&mut self, name: NameId, ty: ExprId, value: ExprId, body: ExprId) -> ExprId {
        let st = self.side(ty);
        let sv = self.side(value);
        let sb = self.side(body);
        let h = hash::mix(
            hash::mix(hash::mix(seed(Kind::Let), st.hash), sv.hash),
            sb.hash,
        );
        let range = max32(
            max32(st.info & SATURATED, sv.info & SATURATED),
            range_under(sb.info & SATURATED),
        );
        let flags =
            ((st.info | sv.info | sb.info) >> 24) as u8 | Flags::HAS_LET | Flags::HAS_BINDER;
        let node = LetNode {
            name,
            ty,
            value,
            body,
        };
        self.intern_expr(Expr::Let(node), hash::finish(h), pack(range, flags))
    }

    /// The natural number literal `n`.
    pub fn mk_nat_lit(&mut self, n: NatId) -> ExprId {
        let h = hash::finish(hash::mix(hash::mix(seed(Kind::Lit), 0), self.nat_hash(n)));
        self.intern_expr(Expr::Lit(Literal::Nat(n)), h, pack(0, Flags::HAS_LIT))
    }

    /// The string literal `s`. The caller checks that `s` is valid UTF-8.
    pub fn mk_str_lit(&mut self, s: StrId) -> ExprId {
        let h = hash::finish(hash::mix(hash::mix(seed(Kind::Lit), 1), self.str_hash(s)));
        self.intern_expr(Expr::Lit(Literal::Str(s)), h, pack(0, Flags::HAS_LIT))
    }

    /// The projection of field `index` of `expr`, which has the structure type `struct_name`.
    pub fn mk_proj(&mut self, struct_name: NameId, index: u32, expr: ExprId) -> ExprId {
        let se = self.side(expr);
        let mut h = hash::mix(seed(Kind::Proj), self.name_hash(struct_name));
        h = hash::mix(hash::mix(h, index), se.hash);
        let flags = (se.info >> 24) as u8 | Flags::HAS_PROJ;
        let node = ProjNode {
            struct_name,
            index,
            expr,
        };
        self.intern_expr(
            Expr::Proj(node),
            hash::finish(h),
            pack(se.info & SATURATED, flags),
        )
    }

    /// The free variable with de Bruijn level `level` and type `ty` (spec 04.4).
    pub fn mk_fvar(&mut self, level: u32, ty: ExprId) -> ExprId {
        let st = self.side(ty);
        let h = hash::mix(hash::mix(seed(Kind::FVar), level), st.hash);
        let flags = (st.info >> 24) as u8 | Flags::HAS_FVAR;
        self.intern_expr(
            Expr::FVar(level, ty),
            hash::finish(h),
            pack(st.info & SATURATED, flags),
        )
    }

    /// Interns a natural number literal. The hash covers every limb (spec 04.2.3).
    pub fn intern_nat(&mut self, n: Nat) -> NatId {
        let h = match &n {
            Nat::Small(x) => {
                let count = n.limb_count();
                hash::finish(hash::word64(hash::mix(NAT_SEED, count as u32), *x))
            }
            // A large value has at least two limbs, so its hash does not need to be the hash of a small value with the same limbs.
            Nat::Large(v) => hash::limbs(NAT_SEED, v),
        };
        let mut pos = self.nat_table.start(h);
        let mut found: u32 = 0;
        let mut walking = true;
        while walking {
            match self.nat_table.get(pos) {
                Probe::Free => walking = false,
                Probe::Full(hh, v) => {
                    if hh == h && self.nats[low(v) as usize] == n {
                        found = low(v) + 1;
                        walking = false;
                    } else {
                        pos = self.nat_table.next(pos);
                    }
                }
            }
        }
        if found != 0 {
            NatId(found - 1)
        } else if self.nats.len() >= u32::MAX as usize - 1
            || (!self.nats.is_empty()
                && self.over_budget(n.limb_count() * 8 + core::mem::size_of::<Nat>()))
        {
            // The array is at its capacity limit, or the literal would make the store go above its budget. Literal 0 is a valid handle, because the array is not empty.
            self.full = true;
            NatId(0)
        } else {
            let id = self.nats.len() as u32;
            if let Nat::Large(v) = &n {
                self.nat_heap += v.capacity() * 8;
            }
            self.nats.push(n);
            self.nat_hash.push(h);
            self.nat_table.put(pos, h, raw(id));
            NatId(id)
        }
    }

    /// The value of a natural number literal.
    pub fn nat(&self, n: NatId) -> &Nat {
        &self.nats[n.0 as usize]
    }

    /// The hash of a natural number literal.
    pub fn nat_hash(&self, n: NatId) -> u32 {
        self.nat_hash[n.0 as usize]
    }

    /// The number of natural number literals.
    pub fn nat_count(&self) -> usize {
        self.nats.len()
    }
}
