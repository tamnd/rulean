//! The term store: handles, per-kind node arrays, interning tables and tiers. See spec section 04.
//!
//! This crate is part of the verified core. It uses only `core` and `alloc` (spec 03.3).
//!
//! The store interns every object: strings, names, levels, level lists, natural number literals and expressions. Two structurally equal objects get the same handle, so the equality of handles is the equality of objects. Each expression node has a side record with its hash, its loose bound variable range and its flags. The store computes them when it makes the node. It never reads them from an input (spec 04.1).
//!
//! **Capacity.** An array of one kind holds at most 2^27 nodes (spec 04.2.1). When an array is full, the store sets a flag and returns a handle to an old node. The result is then wrong, so the driver must check `Store::is_full` and decline before it reports any verdict.

#![no_std]
#![forbid(unsafe_code)]
// The `vec!` macro is outside the modelled `Vec` functions of spec 10.6, so the code uses `with_capacity` and `push`.
#![allow(clippy::vec_init_then_push)]
// `is_empty` is outside the modelled `Vec` functions too.
#![allow(clippy::len_zero)]
// `Vec::clear` is outside the modelled functions too.
#![allow(clippy::manual_clear)]

extern crate alloc;

pub mod expr;
pub mod hash;
pub mod ids;
pub mod level;
pub mod name;
pub mod table;

pub use expr::{Binder, Expr, Flags, LetNode, Literal, ProbeStats, ProjNode, SATURATED};
pub use ids::{
    BinderInfo, ExprId, KIND_COUNT, Kind, LevelId, LevelListId, NameId, NatId, Raw, StrId, Tier,
};
pub use level::Level;
pub use name::Name;

use alloc::vec::Vec;
use rulean_nat::Nat;
use table::Table;

/// A part of a flat array: the items `start..start + len`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub len: usize,
}

/// The side record of an expression node (spec 04.2.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Side {
    /// The structural hash of the node.
    pub hash: u32,
    /// The loose bound variable range in bits 0..23 and the flags in bits 24..31.
    pub info: u32,
}

/// The frozen expressions of another store, which a store can read and cannot change (spec perf/13.2). A worker of the check stage has the store of the main checker as its base, so the workers share one copy of the frozen expressions.
pub trait Base {
    /// True if the base has frozen expressions. If it is false, the store does not call the other functions.
    fn shared(&self) -> bool;
    /// The frozen node with the index `i` of the kind `k` in the base.
    fn base_node(&self, k: Kind, i: usize) -> Expr;
    /// The side record of the frozen node with the index `i` of the kind with the number `k` in the base.
    fn base_side(&self, k: usize, i: usize) -> Side;
    /// Looks for `node` with the hash `h` in the frozen table of the base. The result is true and the handle if the base has the node.
    fn base_find(&self, node: Expr, h: u32, stats: &mut ProbeStats) -> (bool, Raw);
    /// The number of frozen nodes of each kind in the base.
    fn base_counts(&self) -> [usize; ids::KIND_COUNT];
}

/// No base. This is the default, and then the store has all its expressions.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoBase;

impl Base for NoBase {
    #[inline(always)]
    fn shared(&self) -> bool {
        false
    }
    fn base_node(&self, _k: Kind, _i: usize) -> Expr {
        Expr::BVar(0)
    }
    fn base_side(&self, _k: usize, _i: usize) -> Side {
        Side { hash: 0, info: 0 }
    }
    fn base_find(&self, _node: Expr, _h: u32, _stats: &mut ProbeStats) -> (bool, Raw) {
        (false, 0)
    }
    fn base_counts(&self) -> [usize; ids::KIND_COUNT] {
        [0; ids::KIND_COUNT]
    }
}

/// The store of one run. A store with a base (`B`) reads the frozen expressions of the base, and has only the frozen expressions that it makes after the base (spec perf/13.2).
#[derive(Clone, Debug)]
pub struct Store<B: Base = NoBase> {
    // Strings: the bytes of all strings in one array.
    pub(crate) str_bytes: Vec<u8>,
    pub(crate) str_spans: Vec<Span>,
    pub(crate) str_hash: Vec<u32>,
    pub(crate) str_table: Table,
    // Names.
    pub(crate) names: Vec<Name>,
    pub(crate) name_hash: Vec<u32>,
    pub(crate) name_table: Table,
    // Levels.
    pub(crate) levels: Vec<Level>,
    pub(crate) level_hash: Vec<u32>,
    pub(crate) level_param: Vec<bool>,
    pub(crate) level_table: Table,
    // Level lists: the items of all lists in one array.
    pub(crate) list_items: Vec<LevelId>,
    pub(crate) list_spans: Vec<Span>,
    pub(crate) list_hash: Vec<u32>,
    pub(crate) list_param: Vec<bool>,
    pub(crate) list_table: Table,
    // Natural number literals.
    pub(crate) nats: Vec<Nat>,
    pub(crate) nat_hash: Vec<u32>,
    pub(crate) nat_table: Table,
    // Expressions of the frozen tier.
    pub(crate) exprs: expr::Nodes,
    // Expressions of the scratch tier, and true if new nodes go there (spec 04.8).
    pub(crate) scratch: expr::Nodes,
    pub(crate) use_scratch: bool,
    pub(crate) full: bool,
    // The bytes of the growth that made the store full, or 0 (see `full_need`).
    pub(crate) full_need: usize,
    // The front cache of `mk_app` (see `expr::AppMemo`).
    pub(crate) app_memo: expr::AppMemo,
    /// True while the parse puts the nodes of the export in the frozen tier with no probe of the frozen table (spec perf/19.27).
    pub(crate) no_table: bool,
    // The bytes of the limbs of the large natural number literals.
    pub(crate) nat_heap: usize,
    // The memory budget of the store in bytes (`--max-memory`, spec 12.3). `usize::MAX` is no budget.
    pub(crate) max_bytes: usize,
    // The calls of `intern_expr`, with the calls that find the node (see `interns`).
    pub(crate) interns: u64,
    // The counts of the walks of the expression tables (see `probe_stats`).
    pub(crate) probes: expr::ProbeStats,
    // The base of the frozen expressions.
    pub(crate) base: B,
    // The number of frozen nodes of each kind in the base, so `node` reads no array of the base to find the tier of a handle.
    pub(crate) blen: [usize; ids::KIND_COUNT],
    // The index of the first scratch node of each kind, at the code field of the handle (the 7 codes of `App` have the same offset). `clear_scratch` moves it past the removed nodes, so a scratch handle is not used again while `scratch_gen` does not change.
    pub(crate) soff: [usize; 16],
    // The number of times that the scratch indices started again at 0.
    pub(crate) scratch_gen: u32,
}

impl Default for Store {
    fn default() -> Store {
        Store::new()
    }
}

impl Store {
    /// A copy of the store with the strings, the names, the levels, the level lists and the literals, and no expressions. A worker store with this store as its base starts from this copy (spec perf/13.2).
    pub fn without_exprs(&self) -> Store {
        Store {
            str_bytes: self.str_bytes.clone(),
            str_spans: self.str_spans.clone(),
            str_hash: self.str_hash.clone(),
            str_table: self.str_table.clone(),
            names: self.names.clone(),
            name_hash: self.name_hash.clone(),
            name_table: self.name_table.clone(),
            levels: self.levels.clone(),
            level_hash: self.level_hash.clone(),
            level_param: self.level_param.clone(),
            level_table: self.level_table.clone(),
            list_items: self.list_items.clone(),
            list_spans: self.list_spans.clone(),
            list_hash: self.list_hash.clone(),
            list_param: self.list_param.clone(),
            list_table: self.list_table.clone(),
            nats: self.nats.clone(),
            nat_hash: self.nat_hash.clone(),
            nat_table: self.nat_table.clone(),
            exprs: expr::Nodes::new(false),
            scratch: expr::Nodes::new(true),
            use_scratch: false,
            no_table: false,
            full: self.full,
            full_need: self.full_need,
            app_memo: expr::AppMemo::new(),
            nat_heap: self.nat_heap,
            max_bytes: self.max_bytes,
            interns: 0,
            probes: expr::ProbeStats::default(),
            blen: [0; ids::KIND_COUNT],
            soff: [0; 16],
            scratch_gen: 0,
            base: NoBase,
        }
    }

    /// A new store. It holds the anonymous name, the level zero and the empty level list.
    pub fn new() -> Store {
        Store::empty_with(NoBase)
    }
}

impl<B: Base> Store<B> {
    /// A store with the base `base`, which is a store with no base. `b` is the copy of the base with no expressions (`without_exprs`). The new store has the strings, the names, the levels, the level lists and the literals of `b`, because they are a small part of a store, and no frozen expression of its own. The memory budget is the budget of the base.
    ///
    /// The caller gives the copy, and the trait `Base` does not make it, because a function of the trait that gives a `Store` makes the trait and the type mutually recursive, and the extraction of spec 10.6 does not accept such a group.
    pub fn with_base(base: B, b: Store) -> Store<B> {
        if !base.shared() {
            return Store::empty_with(base);
        }
        let blen = base.base_counts();
        Store {
            str_bytes: b.str_bytes,
            str_spans: b.str_spans,
            str_hash: b.str_hash,
            str_table: b.str_table,
            names: b.names,
            name_hash: b.name_hash,
            name_table: b.name_table,
            levels: b.levels,
            level_hash: b.level_hash,
            level_param: b.level_param,
            level_table: b.level_table,
            list_items: b.list_items,
            list_spans: b.list_spans,
            list_hash: b.list_hash,
            list_param: b.list_param,
            list_table: b.list_table,
            nats: b.nats,
            nat_hash: b.nat_hash,
            nat_table: b.nat_table,
            exprs: expr::Nodes::new(false),
            scratch: expr::Nodes::new(true),
            use_scratch: false,
            no_table: false,
            full: b.full,
            full_need: b.full_need,
            app_memo: expr::AppMemo::new(),
            nat_heap: b.nat_heap,
            max_bytes: b.max_bytes,
            interns: 0,
            probes: expr::ProbeStats::default(),
            blen,
            soff: [0; 16],
            scratch_gen: 0,
            base,
        }
    }

    /// A new store with the base `base` and the first names and levels.
    fn empty_with(base: B) -> Store<B> {
        let mut s = Store {
            str_bytes: Vec::new(),
            str_spans: Vec::new(),
            str_hash: Vec::new(),
            str_table: Table::new(false),
            names: Vec::new(),
            name_hash: Vec::new(),
            name_table: Table::new(false),
            levels: Vec::new(),
            level_hash: Vec::new(),
            level_param: Vec::new(),
            level_table: Table::new(false),
            list_items: Vec::new(),
            list_spans: Vec::new(),
            list_hash: Vec::new(),
            list_param: Vec::new(),
            list_table: Table::new(false),
            nats: Vec::new(),
            nat_hash: Vec::new(),
            nat_table: Table::new(false),
            exprs: expr::Nodes::new(false),
            scratch: expr::Nodes::new(true),
            use_scratch: false,
            no_table: false,
            full: false,
            full_need: 0,
            app_memo: expr::AppMemo::new(),
            nat_heap: 0,
            max_bytes: usize::MAX,
            interns: 0,
            probes: expr::ProbeStats::default(),
            base,
            blen: [0; ids::KIND_COUNT],
            soff: [0; 16],
            scratch_gen: 0,
        };
        s.init_names();
        s.init_levels();
        s
    }

    /// True if an array of the store was full. Then some handles are wrong, and the driver must decline (see the crate documentation).
    pub fn is_full(&self) -> bool {
        self.full
    }

    /// The bytes that the growth of an expression array or table would add when the store became full because of its budget. The value is 0 if the store is not full, or if the cause was not the growth of an expression tier. A report gives it, so a resource failure shows the size of the step that went over the budget.
    pub fn full_need(&self) -> usize {
        self.full_need
    }

    /// The calls of `intern_expr` since the store was made, with the calls that find the node. This is a part of the work count of the report (spec 08.7.4).
    pub fn interns(&self) -> u64 {
        self.interns
    }

    /// The counts of the walks of the expression tables since the store was made (spec perf/05.5). They are not a part of the work count.
    pub fn probe_stats(&self) -> expr::ProbeStats {
        self.probes
    }

    /// Sets the memory budget of the store in bytes (`--max-memory`, spec 12.3). When an array of expressions must grow and the store would then use more than `bytes`, the store is full, as at the capacity limit. `usize::MAX` is no budget, and this is the default.
    pub fn set_max_bytes(&mut self, bytes: usize) {
        self.max_bytes = bytes;
    }

    /// The memory budget of the store in bytes. `usize::MAX` is no budget.
    pub fn max_bytes(&self) -> usize {
        self.max_bytes
    }

    /// True if the store would use more than its budget after `extra` more bytes. With no budget, this is always false. The cost is a few additions, so a caller can use it at each growth of an array. A reader uses it for its own tables, which are not in the store (spec 05.11.1).
    pub fn over_budget(&self, extra: usize) -> bool {
        self.max_bytes != usize::MAX && self.memory().total().saturating_add(extra) > self.max_bytes
    }

    /// The bytes of the arrays and the table of the scratch tier of the expressions. `memory` counts them in its parts `exprs` and `tables`.
    pub fn scratch_bytes(&self) -> usize {
        self.scratch.bytes() + self.scratch.table.bytes()
    }

    /// The number of bytes that the arrays and tables of the store use, without the allocator overhead. This is the measure of spec 04.9.
    pub fn memory(&self) -> Memory {
        let tables = self.str_table.bytes()
            + self.name_table.bytes()
            + self.level_table.bytes()
            + self.list_table.bytes()
            + self.nat_table.bytes()
            + self.exprs.table.bytes()
            + self.scratch.table.bytes();
        let nat_bytes = self.nats.capacity() * core::mem::size_of::<Nat>() + self.nat_heap;
        Memory {
            exprs: self.exprs.bytes() + self.scratch.bytes() + self.app_memo.bytes(),
            names: self.names.capacity() * core::mem::size_of::<Name>()
                + self.name_hash.capacity() * 4,
            strings: self.str_bytes.capacity()
                + self.str_spans.capacity() * core::mem::size_of::<Span>()
                + self.str_hash.capacity() * 4,
            levels: self.levels.capacity() * core::mem::size_of::<Level>()
                + self.level_hash.capacity() * 5
                + self.list_items.capacity() * 4
                + self.list_spans.capacity() * core::mem::size_of::<Span>()
                + self.list_hash.capacity() * 5,
            nats: nat_bytes + self.nat_hash.capacity() * 4,
            tables,
        }
    }
}

/// The memory of a store, in bytes, by part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Memory {
    /// Expression node arrays and side records.
    pub exprs: usize,
    pub names: usize,
    pub strings: usize,
    /// Levels and level lists.
    pub levels: usize,
    pub nats: usize,
    /// The slots of all interning tables.
    pub tables: usize,
}

impl Memory {
    /// The sum of all parts.
    pub fn total(&self) -> usize {
        self.exprs + self.names + self.strings + self.levels + self.nats + self.tables
    }
}
