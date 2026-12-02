//! The value arena of engine V (spec perf/19.3).
//!
//! Each value, environment and level substitution is hash-consed when it is made. A neutral value is interned in one step with its arguments: its hash mixes the head and each argument, and a spine has no table of its own (spec perf/19.3). The hash of a node mixes its kind and the handles of its fields, which are already hash-consed, so a hash costs a fixed number of steps, and two equal nodes have the same handle. The memo slots of a value (`whnf_core`, `whnf`, the type, and the value of a `Susp` node) are in the record of the value, with its node.
//!
//! A local is a neutral value with a `Local` head: its depth, its type and, for a `let`, its value. Because a local is hash-consed like each other value, the local of a depth and a type is the same value in each declaration (spec perf/19.9).
//!
//! The arena keeps its nodes across declarations. `reset` removes all nodes, and the session calls it when the arena is larger than its limit.

use crate::fxhash;
use alloc::vec::Vec;
use rulean_nat::Nat;
use rulean_store::ids::Raw;
use rulean_store::table::{Probe, Table};
use rulean_store::{ExprId, LevelId, LevelListId, Literal, NameId};

/// A handle to a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct VId(pub u32);

impl VId {
    /// No value. A memo slot with no result and a local with no `let` value have it.
    pub const NONE: VId = VId(u32::MAX);
}

/// A handle to an environment. Bound variable 0 is the head of the list.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct VEnv(pub u32);

impl VEnv {
    /// The empty environment.
    pub const NIL: VEnv = VEnv(u32::MAX);
}

/// A handle to a spine. The last argument is the head of the list.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct VSpine(pub u32);

impl VSpine {
    /// The empty spine.
    pub const NIL: VSpine = VSpine(u32::MAX);
}

/// A handle to a level substitution: the level parameters of a constant and a list of levels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct VSub(pub u32);

impl VSub {
    /// The identity substitution, for the levels of the declaration that is checked.
    pub const ID: VSub = VSub(0);
}

/// The head of a neutral value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VHead {
    /// A local: its depth, its type, and its value for a `let` or `VId::NONE`.
    Local(u32, VId, VId),
    /// A constant with its levels. The constant can unfold, because delta is a step of `whnf`.
    Const(NameId, LevelListId),
    /// A stuck projection: the structure name, the field index and the value of the structure.
    Proj(NameId, u32, VId),
}

/// A closure: the body of a binder, the pruned environment of the body, and the level substitution. A typed closure gives the type of the body, not its value (spec perf/19.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VClo {
    pub body: ExprId,
    pub env: VEnv,
    pub sub: VSub,
    pub typed: bool,
    /// True if the body reads its bound variable.
    pub reads: bool,
}

/// A value (spec perf/19.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VNode {
    Sort(LevelId),
    /// A pi type: the domain and the codomain.
    Pi(VId, VClo),
    /// A lambda: the domain and the body.
    Lam(VId, VClo),
    /// A neutral value: a head and its arguments.
    Neu(VHead, VSpine),
    /// A `Nat` literal below 2^63: the low and the high 32 bits.
    Small(u32, u32),
    /// A `Nat` literal of 2^63 or more, or a `String` literal.
    Lit(Literal),
    /// A `Nat` literal that a `Nat` operation of engine V made, at an index of the number array of the arena. The number is not interned in the store, so an intermediate result of a long computation does not stay in the store, and it is not hashed. The arena drops it at its reset.
    Big(u32),
    /// A term that is not evaluated yet, with its environment and its level substitution. The domain of a lambda has this form. Its value is `eval` of the three fields.
    Susp(ExprId, VEnv, VSub),
    /// An entry of an environment that no body reads. A read of a hole is a fault.
    Hole,
}

/// An environment is a frame or a node. A frame is a run of `env_data` over the frame `base`: bound variable `i` is entry `tail + i` for an entry of the run, and the entries after the run are the entries of `base`. A node has bound variable 0 in `head` and the other entries in the environment `tail`. The form depends only on the length: an environment of at most `ENV_RUN` entries, or of a multiple of `ENV_RUN` entries, is a frame, so two environments with the same entries have the same form, and the hash-cons table gives them the same handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct EnvNode {
    /// Bound variable 0 of a node, or `u32::MAX` for a frame.
    head: u32,
    /// The environment after the head of a node, or the first entry of the run of a frame.
    tail: u32,
    /// The frame under the nodes of a node, or the frame under the run of a frame. `u32::MAX` is the empty environment.
    base: u32,
    /// The count of nodes above `base`, or 0 for a frame.
    depth: u32,
    /// The count of entries.
    len: u32,
}

/// The distance between two frame lengths. Each environment of at most `ENV_RUN` entries is a frame, so a push on a short environment copies it, and a read is one step. Above `ENV_RUN`, a read follows at most `ENV_RUN - 1` links to the top frame, and a push copies at most `ENV_RUN` entries, only at a multiple of `ENV_RUN`.
const ENV_RUN: u32 = 64;

/// The largest frame length that is not more than `n`.
fn frame_floor(n: u32) -> u32 {
    if n <= ENV_RUN { n } else { n - n % ENV_RUN }
}

/// A spine is a run of `spine_data`: argument `i` is entry `start + i`, the first argument first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SpineNode {
    start: u32,
    len: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SubNode {
    cnst: NameId,
    levels: LevelListId,
}

/// The number of nodes in each array of the arena.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VCounts {
    pub values: usize,
    pub envs: usize,
    pub spines: usize,
    pub subs: usize,
}

/// A memo slot of a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    /// The weak head normal form without delta.
    WhnfCore,
    /// The weak head normal form.
    Whnf,
    /// The type.
    Type,
    /// The value of a `Susp` node.
    Force,
    /// The result of one delta step on a `Neu` node with a constant head. It uses the field of `Force`, because a `Susp` node is never a `Neu` node.
    Unfold,
}

/// A value with its memo slots. The node and the memos of a value are in one record, so a read of a value and of its memos uses one cache line.
#[derive(Clone, Copy, Debug)]
struct VRec {
    node: VNode,
    whnf_core: u32,
    whnf: u32,
    ty: u32,
    forced: u32,
    /// True if the value has a local, as `has_fvar` of a term in engine R.
    open: bool,
}

/// The value arena of one worker.
#[derive(Clone, Debug)]
pub struct VArena {
    recs: Vec<VRec>,
    envs: Vec<EnvNode>,
    /// True for each environment with an entry that has a local.
    env_open: Vec<bool>,
    /// The hash of the entries of each environment before the last step of the hash, so that a push extends it.
    env_hashes: Vec<u32>,
    env_data: Vec<VId>,
    /// The entries of a new frame, bound variable 0 first.
    env_scratch: Vec<VId>,
    spines: Vec<SpineNode>,
    /// True for each spine with an argument that has a local.
    spine_open: Vec<bool>,
    /// The hash of the arguments of each spine before the last step of the hash, so that an append extends it.
    spine_hashes: Vec<u32>,
    spine_data: Vec<VId>,
    subs: Vec<SubNode>,
    value_table: Table,
    env_table: Table,
    sub_table: Table,
    /// The numbers of the `Big` values, and their bytes.
    bigs: Vec<Nat>,
    big_bytes: usize,
    /// The handle of the hole value, or `VId::NONE` before its first use after a reset.
    hole_v: VId,
    /// The limit of the count of values. At the limit `full` is true, and the caller stops at its next test.
    limit: usize,
}

impl Default for VArena {
    fn default() -> VArena {
        VArena::new()
    }
}

const SEED_SORT: u32 = 0x51;
const SEED_PI: u32 = 0x52;
const SEED_LAM: u32 = 0x53;
const SEED_NEU: u32 = 0x54;
const SEED_SMALL: u32 = 0x55;
const SEED_LIT: u32 = 0x56;
const SEED_SUSP: u32 = 0x57;
const SEED_HOLE: u32 = 0x58;
const SEED_ENV: u32 = 0x59;
const SEED_SPINE: u32 = 0x5a;
const SEED_SUB: u32 = 0x5b;

/// The default limit of the count of values, 2^24.
pub const V_LIMIT: usize = 1 << 24;

fn mix_head(h: u32, x: VHead) -> u32 {
    match x {
        VHead::Local(d, t, v) => {
            fxhash::mix(fxhash::mix(fxhash::mix(fxhash::mix(h, 1), d), t.0), v.0)
        }
        VHead::Const(n, ls) => fxhash::mix(fxhash::mix(fxhash::mix(h, 2), n.0), ls.0),
        VHead::Proj(n, i, v) => {
            fxhash::mix(fxhash::mix(fxhash::mix(fxhash::mix(h, 3), n.0), i), v.0)
        }
    }
}

fn mix_clo(h: u32, c: VClo) -> u32 {
    let h = fxhash::mix_raw(h, c.body.0);
    let h = fxhash::mix(fxhash::mix(h, c.env.0), c.sub.0);
    fxhash::mix(h, c.typed as u32)
}

/// The hash of a value that is not a neutral value. It reads only the fields, so it is O(1). The hash of a neutral value mixes its arguments, and `mk_neu` makes it.
fn node_hash(n: VNode) -> u32 {
    let h = match n {
        VNode::Sort(l) => fxhash::mix(SEED_SORT, l.0),
        VNode::Pi(d, c) => mix_clo(fxhash::mix(SEED_PI, d.0), c),
        VNode::Lam(d, c) => mix_clo(fxhash::mix(SEED_LAM, d.0), c),
        VNode::Neu(..) => SEED_NEU,
        VNode::Small(lo, hi) => fxhash::mix(fxhash::mix(SEED_SMALL, lo), hi),
        VNode::Big(i) => fxhash::mix(fxhash::mix(SEED_SMALL, 0x42), i),
        VNode::Lit(Literal::Nat(n)) => fxhash::mix(fxhash::mix(SEED_LIT, 0), n.0),
        VNode::Lit(Literal::Str(s)) => fxhash::mix(fxhash::mix(SEED_LIT, 1), s.0),
        VNode::Susp(e, env, sub) => {
            fxhash::mix(fxhash::mix(fxhash::mix_raw(SEED_SUSP, e.0), env.0), sub.0)
        }
        VNode::Hole => SEED_HOLE,
    };
    fxhash::finish(h)
}

impl VArena {
    /// An empty arena with the default limit.
    pub fn new() -> VArena {
        VArena::with_limit(V_LIMIT)
    }

    /// An empty arena with a limit of `limit` values.
    pub fn with_limit(limit: usize) -> VArena {
        let mut a = VArena {
            recs: Vec::new(),
            env_open: Vec::new(),
            spine_open: Vec::new(),
            envs: Vec::new(),
            env_hashes: Vec::new(),
            env_data: Vec::new(),
            env_scratch: Vec::new(),
            spines: Vec::new(),
            spine_hashes: Vec::new(),
            spine_data: Vec::new(),
            subs: Vec::new(),
            value_table: Table::new(false),
            env_table: Table::new(false),
            sub_table: Table::new(false),
            bigs: Vec::new(),
            big_bytes: 0,
            hole_v: VId::NONE,
            limit,
        };
        a.push_identity();
        a
    }

    /// The substitution 0 is the identity. It has no constant, and no other substitution is equal to it.
    fn push_identity(&mut self) {
        self.subs.push(SubNode {
            cnst: NameId(u32::MAX),
            levels: LevelListId(u32::MAX),
        });
    }

    pub fn table_slots(&self) -> usize {
        self.value_table.capacity() + self.env_table.capacity() + self.sub_table.capacity()
    }

    /// Removes all nodes and all memos. The arrays and the tables keep their capacity.
    pub fn reset(&mut self) {
        self.recs.truncate(0);
        self.env_open.truncate(0);
        self.spine_open.truncate(0);
        self.envs.truncate(0);
        self.env_hashes.truncate(0);
        self.env_data.truncate(0);
        self.spines.truncate(0);
        self.spine_hashes.truncate(0);
        self.spine_data.truncate(0);
        self.subs.truncate(0);
        self.bigs.truncate(0);
        self.big_bytes = 0;
        self.value_table.clear();
        self.env_table.clear();
        self.sub_table.clear();
        self.hole_v = VId::NONE;
        self.push_identity();
    }

    /// True if the count of values is at the limit. Each new value still gets a valid handle, so the caller can stop at its next test.
    pub fn full(&self) -> bool {
        self.recs.len() >= self.limit
    }

    /// The number of nodes in each array.
    pub fn counts(&self) -> VCounts {
        VCounts {
            values: self.recs.len(),
            envs: self.envs.len(),
            spines: self.spines.len(),
            subs: self.subs.len(),
        }
    }

    /// The bytes of the values, the environments, the spines and the table entries that are in use. A reset keeps the capacity of the arrays, so the limit of the session compares this count and not `bytes`.
    pub fn live_bytes(&self) -> usize {
        self.recs.len() * core::mem::size_of::<VRec>()
            + self.envs.len() * (core::mem::size_of::<EnvNode>() + 4)
            + self.env_data.len() * 4
            + self.spines.len() * (core::mem::size_of::<SpineNode>() + 4)
            + self.spine_data.len() * 4
            + self.subs.len() * core::mem::size_of::<SubNode>()
            + (self.value_table.len() + self.env_table.len() + self.sub_table.len()) * 16
            + self.big_bytes
    }

    /// The bytes of the arrays and the tables, with their capacity.
    pub fn bytes(&self) -> usize {
        self.recs.capacity() * core::mem::size_of::<VRec>()
            + self.envs.capacity() * (core::mem::size_of::<EnvNode>() + 4)
            + self.env_data.capacity() * 4
            + self.spines.capacity() * (core::mem::size_of::<SpineNode>() + 4)
            + self.spine_data.capacity() * 4
            + self.subs.capacity() * core::mem::size_of::<SubNode>()
            + self.value_table.bytes()
            + self.env_table.bytes()
            + self.sub_table.bytes()
            + self.big_bytes
    }

    /// A new `Big` value for the number `n`. Two calls with the same number give two values, so the equality of two `Big` values compares the numbers.
    pub fn big(&mut self, n: Nat) -> VId {
        let i = self.bigs.len() as u32;
        self.big_bytes += n.limb_count() * 8 + core::mem::size_of::<Nat>();
        self.bigs.push(n);
        self.mk(VNode::Big(i))
    }

    /// The number of the `Big` value at index `i`.
    pub fn big_nat(&self, i: u32) -> &Nat {
        &self.bigs[i as usize]
    }

    /// The value of the node `n`: the handle of an equal node, or a new handle.
    pub fn mk(&mut self, n: VNode) -> VId {
        if let VNode::Neu(x, sp) = n {
            return self.mk_neu(x, sp, &[]);
        }
        let h = node_hash(n);
        let mut pos = self.value_table.start(h);
        let mut found = VId::NONE;
        let mut walking = true;
        while walking {
            match self.value_table.get(pos) {
                Probe::Free => walking = false,
                Probe::Full(h2, x) => {
                    if h2 == h && self.recs[x as usize].node == n {
                        found = VId(rulean_store::ids::low(x));
                        walking = false;
                    } else {
                        pos = self.value_table.next(pos);
                    }
                }
            }
        }
        if found != VId::NONE {
            return found;
        }
        self.push_value(pos, h, n)
    }

    /// The neutral value with the head `x` and the arguments of `prefix` followed by `xs`. The hash mixes the head and each argument, and one probe of the value table finds an equal value. The spine of a new value is made only after a miss, so a hit makes no spine.
    pub fn mk_neu(&mut self, x: VHead, prefix: VSpine, xs: &[VId]) -> VId {
        let lp = self.spine_len(prefix);
        let n = lp + xs.len() as u32;
        let mut raw = self.spine_raw_hash(prefix);
        let mut k = 0;
        while k < xs.len() {
            raw = fxhash::mix(raw, xs[k].0);
            k += 1;
        }
        let h = fxhash::finish(fxhash::mix(mix_head(SEED_NEU, x), raw));
        let mut pos = self.value_table.start(h);
        let mut found = VId::NONE;
        let mut walking = true;
        while walking {
            match self.value_table.get(pos) {
                Probe::Free => walking = false,
                Probe::Full(h2, y) => {
                    if h2 == h && self.neu_is(y, x, prefix, n, xs) {
                        found = VId(rulean_store::ids::low(y));
                        walking = false;
                    } else {
                        pos = self.value_table.next(pos);
                    }
                }
            }
        }
        if found != VId::NONE {
            return found;
        }
        let sp = if xs.is_empty() {
            prefix
        } else {
            self.new_spine(prefix, lp, xs, raw)
        };
        self.push_value(pos, h, VNode::Neu(x, sp))
    }

    /// True if the value `y` is the neutral value with the head `x` and the `n` arguments of `prefix` followed by `xs`.
    fn neu_is(&self, y: Raw, x: VHead, prefix: VSpine, n: u32, xs: &[VId]) -> bool {
        match self.recs[y as usize].node {
            VNode::Neu(x2, sp2) => {
                if x2 != x || self.spine_len(sp2) != n {
                    false
                } else if sp2 == prefix && xs.is_empty() {
                    true
                } else {
                    let lp = n - xs.len() as u32;
                    let s2 = self.spine_start(sp2);
                    self.spine_runs_equal(s2, self.spine_start(prefix), lp)
                        && self.spine_run_is(s2 + lp, xs)
                }
            }
            _ => false,
        }
    }

    /// A new spine with the `lp` arguments of `prefix` followed by `xs`. `raw` is the hash of its arguments before the last step.
    fn new_spine(&mut self, prefix: VSpine, lp: u32, xs: &[VId], raw: u32) -> VSpine {
        let p = self.spine_start(prefix);
        let start = self.spine_data.len() as u32;
        let mut i = 0;
        while i < lp {
            let a = self.spine_data[(p + i) as usize];
            self.spine_data.push(a);
            i += 1;
        }
        let mut k = 0;
        while k < xs.len() {
            self.spine_data.push(xs[k]);
            k += 1;
        }
        let n = lp + xs.len() as u32;
        let sp = VSpine(self.spines.len() as u32);
        let open = self.run_open(&self.spine_data, start, n);
        self.spine_open.push(open);
        self.spines.push(SpineNode { start, len: n });
        self.spine_hashes.push(raw);
        sp
    }

    /// Adds the new value `n` with the hash `h` at the free position `pos` of the value table.
    fn push_value(&mut self, pos: usize, h: u32, n: VNode) -> VId {
        let v = VId(self.recs.len() as u32);
        let open = self.node_open(n);
        self.recs.push(VRec {
            node: n,
            whnf_core: u32::MAX,
            whnf: u32::MAX,
            ty: u32::MAX,
            forced: u32::MAX,
            open,
        });
        self.value_table.put(pos, h, v.0 as Raw);
        v
    }

    /// True if the node `n` has a local.
    fn node_open(&self, n: VNode) -> bool {
        match n {
            VNode::Pi(d, c) | VNode::Lam(d, c) => {
                self.recs[d.0 as usize].open || self.env_is_open(c.env)
            }
            VNode::Neu(VHead::Local(..), _) => true,
            VNode::Neu(VHead::Const(..), sp) => self.spine_is_open(sp),
            VNode::Neu(VHead::Proj(_, _, w), sp) => {
                self.recs[w.0 as usize].open || self.spine_is_open(sp)
            }
            VNode::Susp(_, env, _) => self.env_is_open(env),
            _ => false,
        }
    }

    /// True if the value `v` has a local. Engine R tries the `Nat` extension in lazy delta only on terms with no local, and engine V uses this bit for the same rule.
    pub fn is_open(&self, v: VId) -> bool {
        self.recs[v.0 as usize].open
    }

    /// True if an entry of `env` has a local.
    pub fn env_is_open(&self, env: VEnv) -> bool {
        env != VEnv::NIL && self.env_open[env.0 as usize]
    }

    /// True if an argument of `sp` has a local.
    pub fn spine_is_open(&self, sp: VSpine) -> bool {
        sp != VSpine::NIL && self.spine_open[sp.0 as usize]
    }

    /// True if an entry of the run of `n` entries at `start` of `data` has a local.
    fn run_open(&self, data: &[VId], start: u32, n: u32) -> bool {
        let mut i = 0;
        let mut open = false;
        while !open && i < n {
            let x = data[(start + i) as usize];
            open =
                x != VId::NONE && (x.0 as usize) < self.recs.len() && self.recs[x.0 as usize].open;
            i += 1;
        }
        open
    }

    /// The node of the value `v`.
    pub fn node(&self, v: VId) -> VNode {
        self.recs[v.0 as usize].node
    }

    /// The local of depth `depth` with the type `ty`. It is the same value for each call with the same arguments.
    pub fn local(&mut self, depth: u32, ty: VId) -> VId {
        self.mk(VNode::Neu(VHead::Local(depth, ty, VId::NONE), VSpine::NIL))
    }

    /// The local of a `let` of depth `depth` with the type `ty` and the value `val`.
    pub fn let_local(&mut self, depth: u32, ty: VId, val: VId) -> VId {
        self.mk(VNode::Neu(VHead::Local(depth, ty, val), VSpine::NIL))
    }

    /// The hole value.
    pub fn hole(&mut self) -> VId {
        if self.hole_v == VId::NONE {
            self.hole_v = self.mk(VNode::Hole);
        }
        self.hole_v
    }

    /// The memo `slot` of `v`, or `VId::NONE`.
    pub fn memo(&self, v: VId, slot: Slot) -> VId {
        let i = v.0 as usize;
        match slot {
            Slot::WhnfCore => VId(self.recs[i].whnf_core),
            Slot::Whnf => VId(self.recs[i].whnf),
            Slot::Type => VId(self.recs[i].ty),
            Slot::Force => match self.recs[i].node {
                VNode::Susp(..) => VId(self.recs[i].forced),
                _ => VId::NONE,
            },
            Slot::Unfold => match self.recs[i].node {
                VNode::Neu(..) => VId(self.recs[i].forced),
                _ => VId::NONE,
            },
        }
    }

    /// Writes `r` in the memo `slot` of `v`.
    pub fn set_memo(&mut self, v: VId, slot: Slot, r: VId) {
        let i = v.0 as usize;
        match slot {
            Slot::WhnfCore => self.recs[i].whnf_core = r.0,
            Slot::Whnf => self.recs[i].whnf = r.0,
            Slot::Type => self.recs[i].ty = r.0,
            Slot::Force | Slot::Unfold => self.recs[i].forced = r.0,
        }
    }

    /// The environment with `head` as bound variable 0 and `tail` after it. A result of at most `ENV_RUN` entries is a frame, and the cost is its length. Else, except at a multiple of `ENV_RUN`, this is one probe of a node, so the cost does not depend on the length of `tail`.
    pub fn push_env(&mut self, tail: VEnv, head: VId) -> VEnv {
        let n = self.env_len(tail) + 1;
        if n > ENV_RUN {
            return self.env_build(tail, &[head], false);
        }
        let raw = fxhash::mix(self.env_raw_hash(tail), head.0);
        let t = self.flat_start(tail);
        let h = fxhash::finish(raw);
        let mut pos = self.env_table.start(h);
        let mut found = VEnv::NIL;
        let mut walking = true;
        while walking {
            match self.env_table.get(pos) {
                Probe::Free => walking = false,
                Probe::Full(h2, x) => {
                    let e = self.envs[x as usize];
                    if h2 == h
                        && e.depth == 0
                        && e.len == n
                        && e.base == VEnv::NIL.0
                        && self.env_data[e.tail as usize] == head
                        && self.env_runs_equal(e.tail + 1, t, n - 1)
                    {
                        found = VEnv(rulean_store::ids::low(x));
                        walking = false;
                    } else {
                        pos = self.env_table.next(pos);
                    }
                }
            }
        }
        if found != VEnv::NIL {
            return found;
        }
        let start = self.env_data.len() as u32;
        self.env_data.push(head);
        let mut i = 0;
        while i + 1 < n {
            let x = self.env_data[(t + i) as usize];
            self.env_data.push(x);
            i += 1;
        }
        self.flat_insert(pos, h, raw, start, n)
    }

    /// The environment that `push_env` gives when it pushes `xs[0]`, then `xs[1]` and so on, on `tail`. The last value of `xs` is bound variable 0. Only the result is made, and not the environments between.
    pub fn push_env_many(&mut self, tail: VEnv, xs: &[VId]) -> VEnv {
        let k = xs.len() as u32;
        if k == 0 {
            return tail;
        }
        if k == 1 {
            return self.push_env(tail, xs[0]);
        }
        let lt = self.env_len(tail);
        let n = lt + k;
        if n > ENV_RUN {
            return self.env_build(tail, xs, false);
        }
        let mut raw = self.env_raw_hash(tail);
        let mut i = 0;
        while i < xs.len() {
            raw = fxhash::mix(raw, xs[i].0);
            i += 1;
        }
        let t = self.flat_start(tail);
        let h = fxhash::finish(raw);
        let mut pos = self.env_table.start(h);
        let mut found = VEnv::NIL;
        let mut walking = true;
        while walking {
            match self.env_table.get(pos) {
                Probe::Free => walking = false,
                Probe::Full(h2, x) => {
                    let e = self.envs[x as usize];
                    if h2 == h
                        && e.depth == 0
                        && e.len == n
                        && e.base == VEnv::NIL.0
                        && self.env_run_is_rev(e.tail, xs)
                        && self.env_runs_equal(e.tail + k, t, lt)
                    {
                        found = VEnv(rulean_store::ids::low(x));
                        walking = false;
                    } else {
                        pos = self.env_table.next(pos);
                    }
                }
            }
        }
        if found != VEnv::NIL {
            return found;
        }
        let start = self.env_data.len() as u32;
        let mut j = xs.len();
        while j > 0 {
            j -= 1;
            self.env_data.push(xs[j]);
        }
        let mut i = 0;
        while i < lt {
            let x = self.env_data[(t + i) as usize];
            self.env_data.push(x);
            i += 1;
        }
        self.flat_insert(pos, h, raw, start, n)
    }

    /// The environment with the entries `xs`, where `xs[i]` is bound variable `i`.
    pub fn env_of(&mut self, xs: &[VId]) -> VEnv {
        let n = xs.len() as u32;
        if n == 0 {
            return VEnv::NIL;
        }
        if n > ENV_RUN {
            return self.env_build(VEnv::NIL, xs, true);
        }
        let mut raw = SEED_ENV;
        let mut k = xs.len();
        while k > 0 {
            k -= 1;
            raw = fxhash::mix(raw, xs[k].0);
        }
        let h = fxhash::finish(raw);
        let mut pos = self.env_table.start(h);
        let mut found = VEnv::NIL;
        let mut walking = true;
        while walking {
            match self.env_table.get(pos) {
                Probe::Free => walking = false,
                Probe::Full(h2, x) => {
                    let e = self.envs[x as usize];
                    if h2 == h
                        && e.depth == 0
                        && e.len == n
                        && e.base == VEnv::NIL.0
                        && self.env_run_is(e.tail, xs)
                    {
                        found = VEnv(rulean_store::ids::low(x));
                        walking = false;
                    } else {
                        pos = self.env_table.next(pos);
                    }
                }
            }
        }
        if found != VEnv::NIL {
            return found;
        }
        let start = self.env_data.len() as u32;
        let mut i = 0;
        while i < xs.len() {
            self.env_data.push(xs[i]);
            i += 1;
        }
        self.flat_insert(pos, h, raw, start, n)
    }

    /// The first entry of the run of the flat frame `env`, or 0 for the empty environment. `env` has at most `ENV_RUN` entries, so it is a frame with no frame below it.
    fn flat_start(&self, env: VEnv) -> u32 {
        if env == VEnv::NIL {
            0
        } else {
            self.envs[env.0 as usize].tail
        }
    }

    /// True if the runs of `n` entries at `a` and `b` of `env_data` are the same.
    fn env_runs_equal(&self, a: u32, b: u32, n: u32) -> bool {
        let mut i = 0;
        let mut same = true;
        while same && i < n {
            same = self.env_data[(a + i) as usize] == self.env_data[(b + i) as usize];
            i += 1;
        }
        same
    }

    /// True if the run at `start` holds the entries `xs` in order.
    fn env_run_is(&self, start: u32, xs: &[VId]) -> bool {
        let mut i = 0;
        let mut same = true;
        while same && i < xs.len() {
            same = self.env_data[start as usize + i] == xs[i];
            i += 1;
        }
        same
    }

    /// True if the run at `start` holds the entries `xs` in the reverse order: the last value of `xs` first.
    fn env_run_is_rev(&self, start: u32, xs: &[VId]) -> bool {
        let n = xs.len();
        let mut i = 0;
        let mut same = true;
        while same && i < n {
            same = self.env_data[start as usize + i] == xs[n - 1 - i];
            i += 1;
        }
        same
    }

    /// Adds the flat frame of the run of `n` entries at `start`, with the hash `h` at the free slot `pos` of the table.
    fn flat_insert(&mut self, pos: usize, h: u32, raw: u32, start: u32, n: u32) -> VEnv {
        let open = self.run_open(&self.env_data, start, n);
        let e = VEnv(self.envs.len() as u32);
        self.envs.push(EnvNode {
            head: u32::MAX,
            tail: start,
            base: VEnv::NIL.0,
            depth: 0,
            len: n,
        });
        self.env_open.push(open);
        self.env_hashes.push(raw);
        self.env_table.put(pos, h, e.0 as Raw);
        e
    }

    /// Push `p` of `env_build`: `xs[p]`, or `xs[len - 1 - p]` if `rev` is true.
    fn env_pick(xs: &[VId], p: u32, rev: bool) -> VId {
        if rev {
            xs[xs.len() - 1 - p as usize]
        } else {
            xs[p as usize]
        }
    }

    /// The environment of the pushes of `xs` on `tail`, as `push_env_many`, for a result of more than `ENV_RUN` entries. Each frame length (`frame_floor`) on the way up to the result is a frame. A frame holds at most `ENV_RUN` entries of its own and links to the frame below it, so a step copies at most `ENV_RUN` entries. Each push above the last frame is one node.
    fn env_build(&mut self, tail: VEnv, xs: &[VId], rev: bool) -> VEnv {
        let k = xs.len() as u32;
        let mut e = tail;
        let mut l = self.env_len(tail);
        let mut j: u32 = 0;
        let mut framing = true;
        while framing && j < k {
            let target = frame_floor(l + k - j);
            if target <= l {
                framing = false;
            } else {
                // The next frame length above `l`, and the length of the frame below it.
                let f = if target <= ENV_RUN {
                    target
                } else {
                    core::cmp::min(target, l - l % ENV_RUN + ENV_RUN)
                };
                let lo = if f < 2 * ENV_RUN { 0 } else { f - ENV_RUN };
                let m = f - l;
                self.env_scratch.truncate(0);
                let mut p = j + m;
                while p > j {
                    p -= 1;
                    self.env_scratch.push(Self::env_pick(xs, p, rev));
                }
                let mut raw = self.env_raw_hash(e);
                let mut p = j;
                while p < j + m {
                    raw = fxhash::mix(raw, Self::env_pick(xs, p, rev).0);
                    p += 1;
                }
                let lower = self.env_append_scratch(e, lo);
                e = self.env_frame(raw, lower, f);
                j += m;
                l = f;
            }
        }
        while j < k {
            e = self.env_node(e, Self::env_pick(xs, j, rev));
            j += 1;
        }
        e
    }

    /// Adds the entries of `env` above the length `lo` to `env_scratch`, bound variable 0 first, and gives the frame of length `lo` in `env`. If `lo` is 0, all the entries go to `env_scratch`, and the result is the empty environment.
    fn env_append_scratch(&mut self, env: VEnv, lo: u32) -> VEnv {
        let mut e = env;
        while e != VEnv::NIL && self.envs[e.0 as usize].depth > 0 {
            let x = self.envs[e.0 as usize];
            self.env_scratch.push(VId(x.head));
            e = VEnv(x.tail);
        }
        if lo > 0 {
            return e;
        }
        while e != VEnv::NIL {
            let x = self.envs[e.0 as usize];
            let own = self.frame_own(x);
            let mut i = 0;
            while i < own {
                let v = self.env_data[(x.tail + i) as usize];
                self.env_scratch.push(v);
                i += 1;
            }
            e = VEnv(x.base);
        }
        VEnv::NIL
    }

    /// The count of entries that the frame `x` holds itself, and not in the frame below it.
    fn frame_own(&self, x: EnvNode) -> u32 {
        if x.base == VEnv::NIL.0 {
            x.len
        } else {
            x.len - self.envs[x.base as usize].len
        }
    }

    /// The node with `head` as bound variable 0 over `tail`. The result is not a frame length, so a node is its canonical form.
    fn env_node(&mut self, tail: VEnv, head: VId) -> VEnv {
        let raw = fxhash::mix(self.env_raw_hash(tail), head.0);
        let h = fxhash::finish(raw);
        let mut pos = self.env_table.start(h);
        let mut found = VEnv::NIL;
        let mut walking = true;
        while walking {
            match self.env_table.get(pos) {
                Probe::Free => walking = false,
                Probe::Full(h2, x) => {
                    let e = self.envs[x as usize];
                    if h2 == h && e.depth > 0 && e.head == head.0 && e.tail == tail.0 {
                        found = VEnv(rulean_store::ids::low(x));
                        walking = false;
                    } else {
                        pos = self.env_table.next(pos);
                    }
                }
            }
        }
        if found != VEnv::NIL {
            return found;
        }
        let t = self.envs[tail.0 as usize];
        let (base, depth) = if t.depth > 0 {
            (t.base, t.depth + 1)
        } else {
            (tail.0, 1)
        };
        let open = self.value_open(head) || self.env_open[tail.0 as usize];
        let e = VEnv(self.envs.len() as u32);
        self.envs.push(EnvNode {
            head: head.0,
            tail: tail.0,
            base,
            depth,
            len: t.len + 1,
        });
        self.env_open.push(open);
        self.env_hashes.push(raw);
        self.env_table.put(pos, h, e.0 as Raw);
        e
    }

    /// The frame of `len` entries with the entries in `env_scratch` over the frame `lower`. `raw` is the hash of the entries before the last step.
    fn env_frame(&mut self, raw: u32, lower: VEnv, len: u32) -> VEnv {
        let h = fxhash::finish(raw);
        let mut pos = self.env_table.start(h);
        let mut found = VEnv::NIL;
        let mut walking = true;
        while walking {
            match self.env_table.get(pos) {
                Probe::Free => walking = false,
                Probe::Full(h2, x) => {
                    let e = self.envs[x as usize];
                    let same = h2 == h && e.depth == 0 && e.len == len && e.base == lower.0;
                    if same && self.env_frame_is(e.tail) {
                        found = VEnv(rulean_store::ids::low(x));
                        walking = false;
                    } else {
                        pos = self.env_table.next(pos);
                    }
                }
            }
        }
        if found != VEnv::NIL {
            return found;
        }
        let start = self.env_data.len() as u32;
        let mut i = 0;
        let mut open = self.env_is_open(lower);
        while i < self.env_scratch.len() {
            let x = self.env_scratch[i];
            open = open || self.value_open(x);
            self.env_data.push(x);
            i += 1;
        }
        let e = VEnv(self.envs.len() as u32);
        self.envs.push(EnvNode {
            head: u32::MAX,
            tail: start,
            base: lower.0,
            depth: 0,
            len,
        });
        self.env_open.push(open);
        self.env_hashes.push(raw);
        self.env_table.put(pos, h, e.0 as Raw);
        e
    }

    /// True if the run at `start` holds the entries of `env_scratch`.
    fn env_frame_is(&self, start: u32) -> bool {
        let mut i = 0;
        let mut same = true;
        while same && i < self.env_scratch.len() {
            same = self.env_data[start as usize + i] == self.env_scratch[i];
            i += 1;
        }
        same
    }

    /// True if `x` is a value with a local. A hole and `VId::NONE` have no local.
    fn value_open(&self, x: VId) -> bool {
        x != VId::NONE && (x.0 as usize) < self.recs.len() && self.recs[x.0 as usize].open
    }

    /// The hash of the entries of `env` before the last step.
    fn env_raw_hash(&self, env: VEnv) -> u32 {
        if env == VEnv::NIL {
            SEED_ENV
        } else {
            self.env_hashes[env.0 as usize]
        }
    }

    /// The number of entries of `env`.
    pub fn env_len(&self, env: VEnv) -> u32 {
        if env == VEnv::NIL {
            0
        } else {
            self.envs[env.0 as usize].len
        }
    }

    /// Bound variable `i` of `env`, or `VId::NONE` if `env` has at most `i` entries. A read below the nodes goes to the frame in one step, so a read follows at most `ENV_RUN - 1` links and then one link for each `ENV_RUN` entries below the top frame.
    #[inline]
    pub fn env_get(&self, env: VEnv, i: u32) -> VId {
        if env == VEnv::NIL {
            return VId::NONE;
        }
        let x = self.envs[env.0 as usize];
        if i >= x.len {
            return VId::NONE;
        }
        if x.depth == 0 && x.base == VEnv::NIL.0 {
            return self.env_data[(x.tail + i) as usize];
        }
        self.env_get_deep(x, i)
    }

    /// The slow path of `env_get`: entry `i` of the environment `x`, which has links or a lower frame.
    #[inline(never)]
    fn env_get_deep(&self, x: EnvNode, i: u32) -> VId {
        let mut x = x;
        let mut k = i;
        if x.depth > 0 && k >= x.depth {
            k -= x.depth;
            x = self.envs[x.base as usize];
        }
        while x.depth > 0 && k > 0 {
            x = self.envs[x.tail as usize];
            k -= 1;
        }
        if x.depth > 0 {
            return VId(x.head);
        }
        let mut own = self.frame_own(x);
        while k >= own {
            k -= own;
            x = self.envs[x.base as usize];
            own = self.frame_own(x);
        }
        self.env_data[(x.tail + k) as usize]
    }

    /// The hash of the arguments of `sp` before the last step.
    fn spine_raw_hash(&self, sp: VSpine) -> u32 {
        if sp == VSpine::NIL {
            SEED_SPINE
        } else {
            self.spine_hashes[sp.0 as usize]
        }
    }

    /// The first entry of the run of `sp` in `spine_data`, or 0 for the empty spine.
    fn spine_start(&self, sp: VSpine) -> u32 {
        if sp == VSpine::NIL {
            0
        } else {
            self.spines[sp.0 as usize].start
        }
    }

    /// True if the runs of `n` arguments at `a` and at `b` are equal.
    fn spine_runs_equal(&self, a: u32, b: u32, n: u32) -> bool {
        let mut i = 0;
        let mut same = true;
        while same && i < n {
            same = self.spine_data[(a + i) as usize] == self.spine_data[(b + i) as usize];
            i += 1;
        }
        same
    }

    /// True if the run at `start` holds the arguments `xs`.
    fn spine_run_is(&self, start: u32, xs: &[VId]) -> bool {
        let mut i = 0;
        let mut same = true;
        while same && i < xs.len() {
            same = self.spine_data[start as usize + i] == xs[i];
            i += 1;
        }
        same
    }

    /// The number of arguments of `sp`.
    pub fn spine_len(&self, sp: VSpine) -> u32 {
        if sp == VSpine::NIL {
            0
        } else {
            self.spines[sp.0 as usize].len
        }
    }

    /// Argument `i` of `sp`, the first argument at 0. `i` must be less than the length of `sp`.
    pub fn spine_arg(&self, sp: VSpine, i: u32) -> VId {
        self.spine_data[(self.spines[sp.0 as usize].start + i) as usize]
    }

    /// The last argument of a nonempty `sp`.
    pub fn spine_last(&self, sp: VSpine) -> VId {
        let n = self.spines[sp.0 as usize];
        self.spine_data[(n.start + n.len - 1) as usize]
    }

    /// Adds the arguments of `sp` at the end of `out`, the first argument first. It gives the number of arguments.
    pub fn spine_push_args(&self, sp: VSpine, out: &mut Vec<VId>) -> usize {
        let n = self.spine_len(sp);
        let start = self.spine_start(sp);
        let mut i = 0;
        while i < n {
            out.push(self.spine_data[(start + i) as usize]);
            i += 1;
        }
        n as usize
    }

    /// Writes the arguments of `sp` into `out`, the first argument first. `out` is made empty first.
    pub fn spine_args(&self, sp: VSpine, out: &mut Vec<VId>) {
        out.truncate(0);
        self.spine_push_args(sp, out);
    }

    /// The substitution of the level parameters of the constant `cnst` by `levels`.
    pub fn mk_sub(&mut self, cnst: NameId, levels: LevelListId) -> VSub {
        let h = fxhash::finish(fxhash::mix(fxhash::mix(SEED_SUB, cnst.0), levels.0));
        let node = SubNode { cnst, levels };
        let mut pos = self.sub_table.start(h);
        let mut found = VSub::ID;
        let mut walking = true;
        while walking {
            match self.sub_table.get(pos) {
                Probe::Free => walking = false,
                Probe::Full(h2, x) => {
                    if h2 == h && self.subs[x as usize] == node {
                        found = VSub(rulean_store::ids::low(x));
                        walking = false;
                    } else {
                        pos = self.sub_table.next(pos);
                    }
                }
            }
        }
        if found != VSub::ID {
            return found;
        }
        let s = VSub(self.subs.len() as u32);
        self.subs.push(node);
        self.sub_table.put(pos, h, s.0 as Raw);
        s
    }

    /// The constant and the levels of a substitution that is not the identity.
    pub fn sub(&self, s: VSub) -> (NameId, LevelListId) {
        let n = self.subs[s.0 as usize];
        (n.cnst, n.levels)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn clo(body: u32, env: VEnv) -> VClo {
        VClo {
            body: ExprId(body as Raw),
            env,
            sub: VSub::ID,
            typed: false,
            reads: true,
        }
    }

    #[test]
    fn equal_nodes_share_a_handle() {
        let mut a = VArena::new();
        let s0 = a.mk(VNode::Sort(LevelId(0)));
        let s1 = a.mk(VNode::Sort(LevelId(1)));
        assert_ne!(s0, s1);
        assert_eq!(a.mk(VNode::Sort(LevelId(0))), s0);
        let x = a.local(0, s0);
        assert_eq!(a.local(0, s0), x);
        assert_ne!(a.local(1, s0), x);
        assert_ne!(a.let_local(0, s0, s1), x);
        let e = a.push_env(VEnv::NIL, x);
        assert_eq!(a.push_env(VEnv::NIL, x), e);
        let p1 = a.mk(VNode::Pi(s0, clo(7, e)));
        assert_eq!(a.mk(VNode::Pi(s0, clo(7, e))), p1);
        assert_ne!(a.mk(VNode::Lam(s0, clo(7, e))), p1);
        assert_eq!(a.counts().values, 7);
    }

    #[test]
    fn environments_and_spines() {
        let mut a = VArena::new();
        let v: Vec<VId> = (0..5u32).map(|i| a.mk(VNode::Small(i, 0))).collect();
        let mut e = VEnv::NIL;
        for &x in &v {
            e = a.push_env(e, x);
        }
        assert_eq!(a.env_len(e), 5);
        // Bound variable 0 is the last push.
        for i in 0..5u32 {
            assert_eq!(a.env_get(e, i), v[4 - i as usize]);
        }
        assert_eq!(a.env_get(e, 5), VId::NONE);
        let c = VHead::Const(NameId(3), LevelListId(0));
        let mut n1 = a.mk(VNode::Neu(c, VSpine::NIL));
        for &x in &v {
            let s = match a.node(n1) {
                VNode::Neu(_, s) => s,
                _ => VSpine::NIL,
            };
            n1 = a.mk_neu(c, s, &[x]);
        }
        let n2 = a.mk_neu(c, VSpine::NIL, &v);
        assert_eq!(n1, n2);
        let s = match a.node(n2) {
            VNode::Neu(_, s) => s,
            _ => VSpine::NIL,
        };
        assert_eq!(a.spine_len(s), 5);
        assert_eq!(a.spine_last(s), v[4]);
        let mut out = Vec::new();
        a.spine_args(s, &mut out);
        assert_eq!(out, v);
        a.spine_args(VSpine::NIL, &mut out);
        assert!(out.is_empty());
    }

    #[test]
    fn environments_match_a_flat_model() {
        // A linear congruential generator makes a fixed series of steps, so the test is the same on each run.
        let mut a = VArena::new();
        let v: Vec<VId> = (0..6u32).map(|i| a.mk(VNode::Small(i, 0))).collect();
        let mut seed: u32 = 12345;
        let mut envs: Vec<(VEnv, Vec<VId>)> = alloc::vec![(VEnv::NIL, Vec::new())];
        for _ in 0..4000 {
            seed = seed.wrapping_mul(1103515245).wrapping_add(12345);
            let pick = (seed >> 8) as usize % envs.len();
            let (e, model) = envs[pick].clone();
            seed = seed.wrapping_mul(1103515245).wrapping_add(12345);
            let op = (seed >> 8) % 4;
            seed = seed.wrapping_mul(1103515245).wrapping_add(12345);
            let k = 1 + (seed >> 8) as usize % 70;
            let xs: Vec<VId> = (0..k)
                .map(|j| v[(j * 7 + (seed as usize >> 4)) % 6])
                .collect();
            let (e2, m2) = match op {
                0 => {
                    let mut m = model.clone();
                    m.insert(0, xs[0]);
                    (a.push_env(e, xs[0]), m)
                }
                1 => {
                    let mut m = model.clone();
                    for &x in &xs {
                        m.insert(0, x);
                    }
                    (a.push_env_many(e, &xs), m)
                }
                2 => {
                    let mut m = model.clone();
                    m.splice(0..0, xs.iter().copied());
                    let mut all = xs.clone();
                    all.extend(model.iter().copied());
                    (a.env_of(&all), m)
                }
                _ => {
                    let mut e3 = e;
                    let mut m = model.clone();
                    for &x in &xs {
                        e3 = a.push_env(e3, x);
                        m.insert(0, x);
                    }
                    (e3, m)
                }
            };
            assert_eq!(a.env_len(e2), m2.len() as u32);
            for (i, &x) in m2.iter().enumerate() {
                assert_eq!(a.env_get(e2, i as u32), x, "entry {i} of {}", m2.len());
            }
            // Two environments with the same entries have the same handle.
            for (f, fm) in &envs {
                if *fm == m2 {
                    assert_eq!(*f, e2);
                }
            }
            if m2.len() < 3000 {
                envs.push((e2, m2));
            }
        }
    }

    #[test]
    fn substitutions_memos_and_reset() {
        let mut a = VArena::with_limit(3);
        let s = a.mk_sub(NameId(4), LevelListId(9));
        assert_ne!(s, VSub::ID);
        assert_eq!(a.mk_sub(NameId(4), LevelListId(9)), s);
        assert_eq!(a.sub(s), (NameId(4), LevelListId(9)));
        let x = a.mk(VNode::Hole);
        let y = a.mk(VNode::Small(3, 0));
        assert_eq!(a.memo(x, Slot::Whnf), VId::NONE);
        a.set_memo(x, Slot::Whnf, y);
        a.set_memo(x, Slot::Type, x);
        assert_eq!(a.memo(x, Slot::Whnf), y);
        assert_eq!(a.memo(x, Slot::WhnfCore), VId::NONE);
        assert_eq!(a.memo(x, Slot::Type), x);
        assert!(!a.full());
        a.mk(VNode::Small(4, 0));
        assert!(a.full());
        a.reset();
        assert!(!a.full());
        assert_eq!(a.counts().values, 0);
        assert_eq!(a.counts().subs, 1);
        let z = a.mk(VNode::Small(3, 0));
        assert_eq!(z, VId(0));
        assert_eq!(a.memo(z, Slot::Whnf), VId::NONE);
        assert_eq!(a.mk_sub(NameId(4), LevelListId(9)), VSub(1));
    }
}
