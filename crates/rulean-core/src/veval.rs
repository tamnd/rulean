//! Evaluation of engine V (spec perf/19.4 and 19.5).
//!
//! `v_eval(term, env, sub)` gives the value of a stored term in an environment of values, with the level substitution `sub`. It does beta and zeta. Delta is not done here, so a constant is a neutral value. The memo at (term, env, sub) is a direct-mapped table, so a lookup has no walk, and a new entry can take the place of an old entry.
//!
//! A closure keeps only the entries of its environment that its body reads (spec perf/19.5). The entries that the body does not read become holes, and the environment ends after the last entry that the body reads. So two closures that read the same values have the same environment, and the eval memo finds the same entries for them.
//!
//! An argument of an application, the value of a `let` and the domain of a binder are `Susp` nodes if they are not atoms. `v_force` evaluates a `Susp` node at its first read and keeps the value in its memo slot. An argument of a lambda whose body does not read its variable is a hole, and it is not evaluated.
//!
//! Engine V does not give a fault. When it finds a case that it does not handle, it sets `bad`, each function then returns at once, and the caller lets engine R check the declaration.

use alloc::vec::Vec;
use rulean_store::hash;

use crate::fxhash;
use rulean_store::{Base, Expr, ExprId, Kind, LevelId, LevelListId, Raw, Tier};

use crate::env::ConstKind;
use crate::level;
use crate::source::Source;
use crate::tc::Checker;
use crate::vcheck::V_CHECK_BYTES;
use crate::vvalue::{Slot, VArena, VClo, VEnv, VHead, VId, VNode, VSub};

/// The log2 of the number of entries of the eval memo and the infer memo, at the start and at most. The memos start small, so a small export does not pay for large tables, and they grow when they fill (`v_grow`).
const EVAL_BITS_START: u32 = 12;
const EVAL_BITS_MAX: u32 = 20;
/// The log2 of the number of entries of the equality cache, at the start and at most.
const EQ_BITS_START: u32 = 10;
const EQ_BITS_MAX: u32 = 18;
/// The log2 of the number of entries of the mask table.
const MASK_BITS: u32 = 20;
/// The log2 of the number of entries of the prune memo.
const PRUNE_BITS: u32 = 14;
/// The log2 of the number of entries of the atom memo.
const ATOM_BITS: u32 = 16;
/// The log2 of the number of entries of the level memo.
const LEVEL_BITS: u32 = 14;
/// The largest recursion depth of `v_mask`. A deeper node gets the full mask, which is always correct.
const MASK_DEPTH: u32 = 512;
/// The largest recursion depth of engine V. A deeper term makes engine V stop, and engine R checks the declaration.
pub const V_MAX_DEPTH: u32 = 32768;
/// The largest nesting of `v_whnf`, `v_whnf_core` and `v_eq` in engine V. A unary recursion on a large literal nests these calls once for each unit of the literal, and such a check stops early. The limit of `V_MAX_DEPTH` applies to the nesting of terms, such as a long chain of `let` or of beta redexes.
pub const V_RED_DEPTH: u32 = 2048;
/// The largest number of unfolds of engine V in one check. A check that needs more makes engine V stop, and engine R checks the declaration. A unary recursion on a large literal, such as `Nat.sub x 4294967296` with a local `x`, then costs a bounded time.
pub const V_FUEL: u32 = 1 << 17;
/// The largest work count (`VStats::work`) of engine V in one check. The fuel bounds only the unfolds, and this bound also covers the work between two unfolds, so that each check of engine V ends.
pub const V_WORK: u64 = 1 << 26;
/// The mask with all 64 bits.
const FULL: u64 = u64::MAX;

/// The counts of engine V since the checker was made.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VStats {
    /// The calls of `v_eval` on a term that is not an atom.
    pub evals: u64,
    /// The hits of the eval memo.
    pub eval_hits: u64,
    /// The walks of `mask_walk` after a miss of the mask table.
    pub mask_walks: u64,
    /// The arguments that were holes because the body does not read them.
    pub skipped_args: u64,
    /// The resets of the arena.
    pub resets: u64,
    /// The calls of `v_infer` on a term that is not an atom, and the hits of the infer memo.
    pub infers: u64,
    pub infer_hits: u64,
    /// The calls of `v_eq` on two different values, and the hits of the equality cache.
    pub eqs: u64,
    pub eq_hits: u64,
    /// The declaration checks that engine V accepted, and the checks that it gave to engine R.
    pub accepted: u64,
    pub declined: u64,
    /// The accepts of engine V that engine R rejected with `--confirm all`.
    pub disagree: u64,
    /// The unfolds of a definition, and the checks that stopped because they used all the fuel or because the arena became too large.
    pub unfolds: u64,
    pub fuel_stops: u64,
    /// The compares of the arguments before an unfold that stopped and gave false (`v_try_struct`).
    pub try_stops: u64,
    /// The derived rules that engine V made, and their fires (spec perf/21). Each fire also counts as an unfold.
    pub rules: u64,
    pub fires: u64,
    /// The largest work count of one check that engine V accepted.
    pub work_hi: u64,
    /// Measure only: the exits of `v_eq_ground`.
    pub gw: [u64; 10],
    /// Measure only: the retry with the most work: work, head of a, head of b, spine lengths.
    pub rw: [u64; 6],
    /// Measure only: the hook calls of engine G by log2 of the steps, and the sum of the steps.
    pub gt: [u64; 32],
    pub gts: u64,
    /// Measure only: the heads of the first big hook call: the steps, the head of the value, its spine length, the scalar, and the heads of the args.
    pub bh: [u64; 12],
    /// Measure only: the work of engine V on the hook values by log2, the sum, and the stops on the cap.
    pub vt: [u64; 32],
    pub vts: u64,
    pub vstop: u64,
}

impl VStats {
    /// Adds the counts of `b`.
    pub fn add(&mut self, b: &VStats) {
        self.evals += b.evals;
        self.eval_hits += b.eval_hits;
        self.mask_walks += b.mask_walks;
        self.skipped_args += b.skipped_args;
        self.resets += b.resets;
        self.infers += b.infers;
        self.infer_hits += b.infer_hits;
        self.eqs += b.eqs;
        self.eq_hits += b.eq_hits;
        self.accepted += b.accepted;
        self.declined += b.declined;
        self.disagree += b.disagree;
        self.unfolds += b.unfolds;
        self.fuel_stops += b.fuel_stops;
        self.try_stops += b.try_stops;
        self.rules += b.rules;
        self.fires += b.fires;
        if b.work_hi > self.work_hi {
            self.work_hi = b.work_hi;
        }
    }

    /// The work count of engine V, which `V_WORK` bounds: the calls of `v_eval`, `v_infer` and `v_eq` with their memo hits, and the unfolds. A sequential run gives the same count on each machine.
    pub fn work(&self) -> u64 {
        self.evals
            + self.eval_hits
            + self.infers
            + self.infer_hits
            + self.eqs
            + self.eq_hits
            + self.unfolds
    }
}

/// An entry of the eval memo: the term, the environment, the substitution and the value.
#[derive(Clone, Copy, Debug)]
pub(crate) struct EvalEntry {
    pub(crate) t: Raw,
    pub(crate) e: u32,
    pub(crate) s: u32,
    pub(crate) v: u32,
}

/// An entry of the infer memo: the key of the eval memo, the type and the check key.
#[derive(Clone, Copy, Debug)]
pub(crate) struct InferEntry {
    pub(crate) t: Raw,
    pub(crate) e: u32,
    pub(crate) s: u32,
    pub(crate) v: u32,
    pub(crate) c: u32,
}

/// An entry of the equality cache: the two handles and the result.
#[derive(Clone, Copy, Debug)]
pub(crate) struct EqEntry {
    pub(crate) a: u32,
    pub(crate) b: u32,
    pub(crate) r: u8,
}

/// An entry of the prune memo.
#[derive(Clone, Copy, Debug)]
struct PruneEntry {
    e: u32,
    n: u32,
    m: u64,
    r: u32,
}

/// An entry of the mask table.
#[derive(Clone, Copy, Debug)]
struct MaskEntry {
    k: Raw,
    v: u64,
}

/// The state of engine V of one checker: the arena, the memos and the scratch stack.
#[derive(Clone, Debug, Default)]
pub struct VState {
    /// The derived rules (spec perf/21).
    pub d: crate::vderive::DTables,
    pub a: VArena,
    /// The eval memo. An entry is free if its value is `u32::MAX`. Each memo is an array of entries, so a probe reads one cache line.
    memo: Vec<EvalEntry>,
    /// The last eval result of each (term, substitution), with its environment. A miss of the eval memo uses it if the two environments agree on each entry that the term reads.
    projs: Vec<EvalEntry>,
    /// The masks of the terms, at the key of the term. An entry is free if its key is `Raw::MAX`.
    masks: Vec<MaskEntry>,
    /// The values of the sorts, the constants and the literals, at the key (term, substitution). An entry is free if its value is `u32::MAX`.
    atoms: Vec<EvalEntry>,
    /// The prune memo: the result of `v_prune_at` at the key (environment, number of entries, mask). An entry is free if its result is `u32::MAX`.
    prunes: Vec<PruneEntry>,
    /// The level memo, at the key (tag, level or list, substitution). A tag of 1 is a level and a tag of 2 is a level list. An entry is free if its key is 0.
    lvl_k: Vec<u64>,
    lvl_v: Vec<u32>,
    /// The infer memo, at the same key as the eval memo. `c` is 0 for a result of the infer mode, and the check key (`v_check_key`) for a result of the check mode. An entry is free if its value is `u32::MAX`.
    pub(crate) infers: Vec<InferEntry>,
    /// The last infer result of each (term, substitution), with its environment, as `projs` for the eval memo.
    pub(crate) iprojs: Vec<InferEntry>,
    /// The equality cache, at the key (smaller handle, larger handle). `r` is 1 for equal, 2 for not proved equal, and 0 for a free entry.
    pub(crate) eqs: Vec<EqEntry>,
    /// A stack of values. A function that pushes values removes them before it returns.
    pub(crate) stk: Vec<VId>,
    /// True after engine V stopped. Each function then returns at once.
    pub bad: bool,
    pub(crate) depth: u32,
    /// The nesting of `v_whnf`, `v_whnf_core` and `v_eq`.
    pub(crate) rdepth: u32,
    /// The unfolds that the check can still do (`V_FUEL`).
    pub(crate) fuel: u32,
    /// The steps that the running `v_same` call can still do (spec perf/19.21).
    pub(crate) same_fuel: u32,
    /// The work count at the start of the check, the bound of the check (`V_WORK`), and the bound now, which is lower in `v_try_struct`.
    pub(crate) work_start: u64,
    pub(crate) check_end: u64,
    pub(crate) work_end: u64,
    /// The bound of the arena size now. It is `V_CHECK_BYTES`, and it is lower in the retry of `v_eq_core`.
    pub(crate) bytes_end: usize,
    /// The log2 of the sizes of the eval and infer memos and of the equality cache.
    pub(crate) eval_bits: u32,
    pub(crate) eq_bits: u32,
    /// The new entries of the eval and infer memos and of the equality cache since their last growth.
    pub(crate) eval_fills: u64,
    pub(crate) eq_fills: u64,
    /// The largest cut of the environment that a worker used since the last reset (`sched`).
    pub(crate) cut_hi: u32,
    /// The length of the environment at the last check. A shorter environment resets the state.
    pub(crate) env_len: usize,
    /// The `scratch_gen` of the store at the last check. The memos and the values can keep the handles of scratch terms, such as the value of a theorem with the theorem tier. The store does not use a scratch handle again while `scratch_gen` does not change, so a change resets the state (spec perf/19.9).
    pub(crate) scratch_gen: u32,
    /// The level of the sort of the last type that `v_check_type` accepted. `check_constant_val` clears it before the type check, so it is `None` if engine V did not accept the type of the current constant.
    pub(crate) type_level: Option<LevelId>,
    /// The source term of a `Nat` operation, at the key (value, 0). The term has no loose bound variable and the value is its value under the identity substitution, so engine G can compute the value from the term (spec perf/19.33).
    pub(crate) origin: crate::memo::Memo,
    pub stats: VStats,
}

impl VState {
    /// A state with no tables. `v_ready` makes the tables at the first use, so a checker that does not use engine V does not pay for them.
    pub fn new() -> VState {
        VState::default()
    }

    /// True if the tables are made.
    fn ready(&self) -> bool {
        !self.memo.is_empty()
    }

    /// Makes the tables if they are not made yet.
    pub fn make_ready(&mut self) {
        if self.ready() {
            return;
        }
        self.alloc_eval(EVAL_BITS_START);
        self.alloc_eq(EQ_BITS_START);
        let mut i;
        let m = 1usize << MASK_BITS;
        self.masks = Vec::with_capacity(m);
        i = 0;
        while i < m {
            self.masks.push(MaskEntry { k: Raw::MAX, v: 0 });
            i += 1;
        }
        let t = 1usize << ATOM_BITS;
        self.atoms = Vec::with_capacity(t);
        i = 0;
        while i < t {
            self.atoms.push(EvalEntry {
                t: 0,
                e: 0,
                s: 0,
                v: u32::MAX,
            });
            i += 1;
        }
        let p = 1usize << PRUNE_BITS;
        self.prunes = Vec::with_capacity(p);
        i = 0;
        while i < p {
            self.prunes.push(PruneEntry {
                e: 0,
                n: 0,
                m: 0,
                r: u32::MAX,
            });
            i += 1;
        }
        let l = 1usize << LEVEL_BITS;
        self.lvl_k = Vec::with_capacity(l);
        self.lvl_v = Vec::with_capacity(l);
        i = 0;
        while i < l {
            self.lvl_k.push(0);
            self.lvl_v.push(0);
            i += 1;
        }
    }

    /// Makes the eval and infer memos with `2^bits` free entries.
    fn alloc_eval(&mut self, bits: u32) {
        let n = 1usize << bits;
        self.eval_bits = bits;
        self.eval_fills = 0;
        self.memo = Vec::with_capacity(n);
        self.projs = Vec::with_capacity(n);
        self.infers = Vec::with_capacity(n);
        self.iprojs = Vec::with_capacity(n);
        let mut i = 0;
        while i < n {
            self.memo.push(EvalEntry {
                t: 0,
                e: 0,
                s: 0,
                v: u32::MAX,
            });
            self.projs.push(EvalEntry {
                t: 0,
                e: 0,
                s: 0,
                v: u32::MAX,
            });
            self.infers.push(InferEntry {
                t: 0,
                e: 0,
                s: 0,
                v: u32::MAX,
                c: 0,
            });
            self.iprojs.push(InferEntry {
                t: 0,
                e: 0,
                s: 0,
                v: u32::MAX,
                c: 0,
            });
            i += 1;
        }
    }

    /// Makes the equality cache with `2^bits` free entries.
    fn alloc_eq(&mut self, bits: u32) {
        let q = 1usize << bits;
        self.eq_bits = bits;
        self.eq_fills = 0;
        self.eqs = Vec::with_capacity(q);
        let mut i = 0;
        while i < q {
            self.eqs.push(EqEntry { a: 0, b: 0, r: 0 });
            i += 1;
        }
    }

    /// Makes a memo 4 times larger when it got 2 times more new entries than its size since its last growth. The entries are dropped: a memo entry is only a cache, so a lost entry costs time and not a verdict.
    pub(crate) fn v_grow(&mut self) {
        if self.eval_bits < EVAL_BITS_MAX && self.eval_fills > 2u64 << self.eval_bits {
            let b = self.eval_bits + 2;
            self.alloc_eval(if b > EVAL_BITS_MAX { EVAL_BITS_MAX } else { b });
        }
        if self.eq_bits < EQ_BITS_MAX && self.eq_fills > 2u64 << self.eq_bits {
            let b = self.eq_bits + 2;
            self.alloc_eq(if b > EQ_BITS_MAX { EQ_BITS_MAX } else { b });
        }
    }

    /// Removes all values and the memo entries that refer to values. The masks do not refer to values, so they stay. The key of a level entry has a substitution of the arena, and a reset gives the same handle to a different substitution, so the level entries go too.
    pub fn reset(&mut self) {
        self.a.reset();
        self.d.clear();
        let mut i = 0;
        while i < self.lvl_k.len() {
            self.lvl_k[i] = 0;
            i += 1;
        }
        i = 0;
        while i < self.memo.len() {
            self.memo[i].v = u32::MAX;
            self.projs[i].v = u32::MAX;
            self.infers[i].v = u32::MAX;
            self.iprojs[i].v = u32::MAX;
            i += 1;
        }
        i = 0;
        while i < self.eqs.len() {
            self.eqs[i].r = 0;
            i += 1;
        }
        i = 0;
        while i < self.prunes.len() {
            self.prunes[i].r = u32::MAX;
            i += 1;
        }
        i = 0;
        while i < self.atoms.len() {
            self.atoms[i].v = u32::MAX;
            i += 1;
        }
        // The mask of a frozen term stays valid. A scratch handle can name a different term after a reset.
        i = 0;
        while i < self.masks.len() {
            if self.masks[i].k != Raw::MAX && ExprId(self.masks[i].k).tier() == Tier::Scratch {
                self.masks[i].k = Raw::MAX;
            }
            i += 1;
        }
        self.stk.truncate(0);
        self.bad = false;
        self.depth = 0;
        self.rdepth = 0;
        self.cut_hi = 0;
        self.env_len = 0;
        self.origin.clear();
        self.stats.resets += 1;
    }

    /// The bytes of the arena and the tables.
    pub fn bytes(&self) -> usize {
        self.a.bytes()
            + self.memo.capacity() * core::mem::size_of::<EvalEntry>() * 2
            + self.infers.capacity() * core::mem::size_of::<InferEntry>() * 2
            + self.eqs.capacity() * core::mem::size_of::<EqEntry>()
            + self.masks.capacity() * core::mem::size_of::<MaskEntry>()
            + self.prunes.capacity() * core::mem::size_of::<PruneEntry>()
            + self.atoms.capacity() * core::mem::size_of::<EvalEntry>()
            + self.lvl_k.capacity() * 12
    }
}

pub(crate) fn eval_slot(e: ExprId, env: VEnv, sub: VSub, bits: u32) -> usize {
    fxhash::top(
        fxhash::mix_raw(fxhash::mix(fxhash::mix(0x61, env.0), sub.0), e.0),
        bits,
    )
}

pub(crate) fn eq_slot(a: VId, b: VId, bits: u32) -> usize {
    fxhash::top(fxhash::mix(fxhash::mix(0x64, a.0), b.0), bits)
}

pub(crate) fn proj_slot(e: ExprId, sub: VSub, bits: u32) -> usize {
    fxhash::top(fxhash::mix_raw(fxhash::mix(0x66, sub.0), e.0), bits)
}

fn atom_slot(e: ExprId, sub: VSub) -> usize {
    fxhash::top(fxhash::mix_raw(fxhash::mix(0x67, sub.0), e.0), ATOM_BITS)
}

fn mask_slot(e: ExprId) -> usize {
    fxhash::top(fxhash::mix_raw(0x62, e.0), MASK_BITS)
}

fn prune_slot(env: VEnv, n: u32, need: u64) -> usize {
    let h = fxhash::mix(fxhash::mix(hash::word64(0x65, need), n), env.0);
    fxhash::top(h, PRUNE_BITS)
}

fn level_slot(k: u64) -> usize {
    (hash::finish(hash::word64(0x63, k)) >> (32 - LEVEL_BITS)) as usize
}

/// True for a term that `v_eval` evaluates without the memo.
fn is_atom(k: Kind) -> bool {
    matches!(k, Kind::BVar | Kind::Sort | Kind::Const | Kind::Lit)
}

/// The mask of the indices below `n`.
fn low_bits(n: u32) -> u64 {
    if n >= 64 { FULL } else { (1u64 << n) - 1 }
}

impl<S: Source<B>, B: Base> Checker<S, B> {
    /// Stops engine V. Engine R then checks the declaration.
    pub(crate) fn v_stop(&mut self) -> VId {
        self.vs.bad = true;
        VId::NONE
    }

    /// True if the work count is over the bound now (`V_WORK`, or the bound of `v_try_struct`), or if the arena is over the lower bound of the retry of `v_eq_core`. Engine V then stops. The arena size is not checked here outside the retry, because `v_unfold` checks it.
    pub(crate) fn v_spent(&mut self) -> bool {
        if self.vs.stats.work() <= self.vs.work_end
            && (self.vs.bytes_end == V_CHECK_BYTES || self.vs.a.live_bytes() <= self.vs.bytes_end)
        {
            return false;
        }
        if self.vs.work_end == self.vs.check_end {
            self.vs.stats.fuel_stops += 1;
        }
        self.v_stop();
        true
    }

    /// The node of `v` after `v_force`.
    pub fn v_node(&mut self, v: VId) -> VNode {
        let w = self.v_force(v);
        if self.vs.bad {
            return VNode::Hole;
        }
        self.vs.a.node(w)
    }

    /// `v`, with a `Susp` node evaluated. The result is never a `Susp` node.
    pub fn v_force(&mut self, v: VId) -> VId {
        let mut w = v;
        let mut going = !self.vs.bad;
        while going {
            match self.vs.a.node(w) {
                VNode::Susp(e, env, sub) => {
                    let m = self.vs.a.memo(w, Slot::Force);
                    let x = if m != VId::NONE {
                        m
                    } else {
                        let x = self.v_eval(e, env, sub);
                        if !self.vs.bad {
                            self.vs.a.set_memo(w, Slot::Force, x);
                        }
                        x
                    };
                    w = x;
                    going = !self.vs.bad;
                }
                _ => going = false,
            }
        }
        if self.vs.bad { VId::NONE } else { w }
    }

    /// The value of the closed term `e`. Engine V must be ready (`VState::make_ready`).
    pub fn v_eval_closed(&mut self, e: ExprId) -> VId {
        self.vs.make_ready();
        self.v_eval(e, VEnv::NIL, VSub::ID)
    }

    /// `eval(e, env, sub)` (spec perf/19.4).
    pub fn v_eval(&mut self, e: ExprId, env: VEnv, sub: VSub) -> VId {
        if self.vs.bad {
            return VId::NONE;
        }
        // A bound variable reads no memo. A sort, a constant or a literal reads the atom memo, because its value does not depend on the environment.
        if e.kind() == Kind::BVar {
            return self.v_eval_node(e, env, sub);
        }
        if is_atom(e.kind()) {
            return self.v_eval_atom(e, sub);
        }
        if self.vs.depth >= V_MAX_DEPTH {
            return self.v_stop();
        }
        // A closed term has one memo entry. An open term has the full environment in its key, and a miss looks at the last result of the term with the same substitution.
        let range = self.st.loose_range(e);
        let env = if range == 0 { VEnv::NIL } else { env };
        let slot = eval_slot(e, env, sub, self.vs.eval_bits);
        if self.vs.memo[slot].v != u32::MAX
            && self.vs.memo[slot].t == e.0
            && self.vs.memo[slot].e == env.0
            && self.vs.memo[slot].s == sub.0
        {
            self.vs.stats.eval_hits += 1;
            return VId(self.vs.memo[slot].v);
        }
        let ps = proj_slot(e, sub, self.vs.eval_bits);
        if range != 0
            && self.vs.projs[ps].v != u32::MAX
            && self.vs.projs[ps].t == e.0
            && self.vs.projs[ps].s == sub.0
            && self.v_agree(VEnv(self.vs.projs[ps].e), env, e, range)
        {
            self.vs.stats.eval_hits += 1;
            let v = self.vs.projs[ps].v;
            self.vs.memo[slot] = EvalEntry {
                t: e.0,
                e: env.0,
                s: sub.0,
                v,
            };
            return VId(v);
        }
        self.vs.stats.evals += 1;
        self.vs.depth += 1;
        let r = self.v_eval_node(e, env, sub);
        self.vs.depth -= 1;
        if !self.vs.bad {
            self.vs.eval_fills += 1;
            let x = EvalEntry {
                t: e.0,
                e: env.0,
                s: sub.0,
                v: r.0,
            };
            self.vs.memo[slot] = x;
            if range != 0 {
                self.vs.projs[ps] = x;
            }
        }
        r
    }

    /// The value of the sort, constant or literal `e`, with the atom memo.
    fn v_eval_atom(&mut self, e: ExprId, sub: VSub) -> VId {
        let slot = atom_slot(e, sub);
        let x = self.vs.atoms[slot];
        if x.v != u32::MAX && x.t == e.0 && x.s == sub.0 {
            return VId(x.v);
        }
        let r = self.v_eval_node(e, VEnv::NIL, sub);
        if !self.vs.bad {
            self.vs.atoms[slot] = EvalEntry {
                t: e.0,
                e: 0,
                s: sub.0,
                v: r.0,
            };
        }
        r
    }

    fn v_eval_node(&mut self, e: ExprId, env: VEnv, sub: VSub) -> VId {
        match self.st.node(e) {
            Expr::BVar(i) => {
                let v = self.vs.a.env_get(env, i);
                if v == VId::NONE {
                    return self.v_stop();
                }
                match self.vs.a.node(v) {
                    VNode::Hole => self.v_stop(),
                    _ => v,
                }
            }
            Expr::Sort(l) => {
                let l = self.v_level(l, sub);
                self.vs.a.mk(VNode::Sort(l))
            }
            Expr::Const(n, ls) => {
                let ls = self.v_levels(ls, sub);
                self.vs
                    .a
                    .mk(VNode::Neu(VHead::Const(n, ls), crate::vvalue::VSpine::NIL))
            }
            Expr::App(..) => self.v_eval_app(e, env, sub),
            Expr::Lam(b) => {
                let d = self.v_eval_arg(b.dom, env, sub);
                let clo = self.v_closure(b.body, env, sub);
                self.vs.a.mk(VNode::Lam(d, clo))
            }
            Expr::Pi(b) => {
                let d = self.v_eval_arg(b.dom, env, sub);
                let clo = self.v_closure(b.body, env, sub);
                self.vs.a.mk(VNode::Pi(d, clo))
            }
            Expr::Let(l) => {
                let v = if self.v_mask(l.body) & 1 != 0 {
                    self.v_eval_arg(l.value, env, sub)
                } else {
                    self.vs.a.hole()
                };
                let env2 = self.vs.a.push_env(env, v);
                self.v_eval(l.body, env2, sub)
            }
            Expr::Lit(l) => self.vs.a.mk(VNode::Lit(l)),
            Expr::Proj(p) => {
                let v = self.v_eval(p.expr, env, sub);
                self.v_proj(p.struct_name, p.index, v)
            }
            Expr::FVar(..) => self.v_stop(),
        }
    }

    /// The value of an argument, a `let` value or a domain. A term that is not an atom becomes a `Susp` node with the pruned environment of the term (spec perf/19.5). Two suspensions of the same term in contexts that agree on the entries that the term reads are then the same value, and the equality finds them without a force.
    /// The value of the application `e`: the head, then the arguments in order. Only the whole application has a memo entry. When the head is a neutral value, the arguments that are left go into its spine in one step.
    fn v_eval_app(&mut self, e: ExprId, env: VEnv, sub: VSub) -> VId {
        let mut args = self.take_vec();
        let f = crate::expr::app_args(&self.st, e, &mut args);
        let mut r = self.v_eval(f, env, sub);
        let n = args.len();
        let mut i = 0;
        while i < n && !self.vs.bad {
            r = self.v_force(r);
            if self.vs.bad {
                i = n;
            } else if let VNode::Neu(h, sp) = self.vs.a.node(r) {
                let b = self.vs.stk.len();
                while i < n && !self.vs.bad {
                    let va = self.v_eval(args[i], env, sub);
                    self.vs.stk.push(va);
                    i += 1;
                }
                if !self.vs.bad {
                    r = self.vs.a.mk_neu(h, sp, &self.vs.stk[b..]);
                }
                self.vs.stk.truncate(b);
            } else if let VNode::Lam(_, clo) = self.vs.a.node(r)
                && !clo.typed
            {
                let (v, j) = self.v_beta_terms(clo, &args, i, env, sub);
                r = v;
                i = j;
            } else {
                let va = self.v_eval(args[i], env, sub);
                r = self.v_apply(r, va);
                i += 1;
            }
        }
        if !self.vs.bad && n == 2 && sub == VSub::ID {
            self.v_note_origin(e, f, args[0], args[1], r);
        }
        self.give_vec(args);
        if self.vs.bad { VId::NONE } else { r }
    }

    /// Records `e` as the source term of the value `r`, if `e` is a binary `Nat` operation `f a b` with no loose bound variable and an argument that is not a literal. Then `v_nat_step` can give the term to engine G, which computes the value with no new values in the arena (spec perf/19.33).
    fn v_note_origin(&mut self, e: ExprId, f: ExprId, a: ExprId, b: ExprId, r: VId) {
        let c = match self.st.node(f) {
            Expr::Const(c, ls) if ls == self.st.level_list_empty() => c,
            _ => return,
        };
        if self.nat_op_name_index(c) >= self.b.nat_op_names.len() {
            return;
        }
        let lit_a = matches!(self.st.node(a), Expr::Lit(_));
        let lit_b = matches!(self.st.node(b), Expr::Lit(_));
        if (lit_a && lit_b) || crate::expr::has_loose_bvars(&self.st, e) {
            return;
        }
        self.vs.origin.put(Raw::from(r.0), 0, e.0);
    }

    /// `f` applied to the values `stk[b..b + n]`, the first value first. When the head is a neutral value, the values that are left go into its spine in one step.
    pub(crate) fn v_apply_stk(&mut self, f: VId, b: usize, n: usize) -> VId {
        let mut r = f;
        let mut i = 0;
        while i < n && !self.vs.bad {
            r = self.v_force(r);
            if self.vs.bad {
                i = n;
            } else if let VNode::Neu(h, sp) = self.vs.a.node(r) {
                r = self.vs.a.mk_neu(h, sp, &self.vs.stk[b + i..b + n]);
                i = n;
            } else if let VNode::Lam(_, clo) = self.vs.a.node(r)
                && !clo.typed
            {
                let (v, j) = self.v_beta_stk(clo, b, i, n);
                r = v;
                i = j;
            } else {
                let a = self.vs.stk[b + i];
                r = self.v_apply(r, a);
                i += 1;
            }
        }
        if self.vs.bad { VId::NONE } else { r }
    }

    /// The number of arguments from `args.len()` that the lambda closure `clo` takes in one step of `v_beta_terms` or `v_beta_stk`, at least 1. The body of `clo` takes one argument, and each lambda at the head of the body takes one more.
    fn v_beta_count(&self, clo: VClo, avail: usize) -> usize {
        let mut body = clo.body;
        let mut k = 1;
        let mut going = true;
        while going && k < avail {
            match self.st.node(body) {
                Expr::Lam(l) => {
                    body = l.body;
                    k += 1;
                }
                _ => going = false,
            }
        }
        k
    }

    /// The body of the lambda closure `clo` after `k` arguments: the body of `clo`, and then the body of each lambda at its head.
    fn v_beta_body(&self, clo: VClo, k: usize) -> ExprId {
        let mut body = clo.body;
        let mut j = 1;
        while j < k {
            if let Expr::Lam(l) = self.st.node(body) {
                body = l.body;
            }
            j += 1;
        }
        body
    }

    /// The lambda closure `clo` applied to the values of the terms `args[i..]` in `env`, with the lambdas at the head of its body applied in the same step (spec perf/19.4). No value is made for an inner lambda. The result is the value and the index of the first term that is left. A term that the body does not read is not evaluated.
    fn v_beta_terms(
        &mut self,
        clo: VClo,
        args: &[ExprId],
        i: usize,
        env: VEnv,
        sub: VSub,
    ) -> (VId, usize) {
        let k = self.v_beta_count(clo, args.len() - i);
        let b = self.vs.stk.len();
        let mut body = clo.body;
        let mut reads = clo.reads;
        let mut j = 0;
        while j < k && !self.vs.bad {
            let va = if reads {
                self.v_eval(args[i + j], env, sub)
            } else {
                self.vs.stats.skipped_args += 1;
                self.vs.a.hole()
            };
            self.vs.stk.push(va);
            j += 1;
            if j < k
                && let Expr::Lam(l) = self.st.node(body)
            {
                body = l.body;
                reads = self.v_mask(body) & 1 != 0;
            }
        }
        let r = self.v_beta_end(clo, body, b, b + k);
        self.vs.stk.truncate(b);
        (r, i + k)
    }

    /// The lambda closure `clo` applied to the values `stk[b + i..b + n]`, with the lambdas at the head of its body applied in the same step, as `v_beta_terms`.
    fn v_beta_stk(&mut self, clo: VClo, b: usize, i: usize, n: usize) -> (VId, usize) {
        let k = self.v_beta_count(clo, n - i);
        let body = self.v_beta_body(clo, k);
        let r = self.v_beta_end(clo, body, b + i, b + i + k);
        (r, i + k)
    }

    /// The value of `body` in the environment of `clo` with the values `stk[lo..hi]` pushed on it, the first value first.
    fn v_beta_end(&mut self, clo: VClo, body: ExprId, lo: usize, hi: usize) -> VId {
        if self.vs.bad {
            return VId::NONE;
        }
        let env = if self.st.loose_range(body) == 0 {
            VEnv::NIL
        } else {
            self.vs.a.push_env_many(clo.env, &self.vs.stk[lo..hi])
        };
        self.v_eval(body, env, clo.sub)
    }

    pub(crate) fn v_eval_arg(&mut self, e: ExprId, env: VEnv, sub: VSub) -> VId {
        if is_atom(e.kind()) {
            return self.v_eval(e, env, sub);
        }
        let env = self.v_env_of(e, env);
        self.vs.a.mk(VNode::Susp(e, env, sub))
    }

    /// The closure of the binder body `body` in `env`, with the environment pruned (spec perf/19.5).
    pub(crate) fn v_closure(&mut self, body: ExprId, env: VEnv, sub: VSub) -> VClo {
        let reads = self.v_mask(body) & 1 != 0;
        let env = self.v_prune(body, env);
        VClo {
            body,
            env,
            sub,
            typed: false,
            reads,
        }
    }

    /// The environment of the binder body `body`: the entries of `env` that `body` reads, with a hole for each other entry, up to the last entry that `body` reads. Bound variable 0 of the body is the variable of the binder, so entry `i` of `env` is bound variable `i + 1` of the body.
    pub(crate) fn v_prune(&mut self, body: ExprId, env: VEnv) -> VEnv {
        self.v_prune_at(body, env, 1)
    }

    /// The environment of the term `e`: the entries of `env` that `e` reads, with a hole for each other entry, up to the last entry that `e` reads (spec perf/19.5). The memo key of `v_eval` and `v_infer` holds this environment, so a term that is reached under two contexts that differ only in entries that the term does not read has one memo entry.
    /// True if the environments `o` and `env` agree on each entry that `e` reads. `range` is the loose range of `e`.
    pub(crate) fn v_agree(&mut self, o: VEnv, env: VEnv, e: ExprId, range: u32) -> bool {
        if o == env {
            return true;
        }
        if range > 64 || self.vs.a.env_len(o) < range || self.vs.a.env_len(env) < range {
            return false;
        }
        let mut m = self.v_mask(e);
        let mut i = 0;
        let mut same = true;
        while same && m != 0 {
            if m & 1 != 0 {
                same = self.vs.a.env_get(o, i) == self.vs.a.env_get(env, i);
            }
            m >>= 1;
            i += 1;
        }
        same
    }

    pub(crate) fn v_env_of(&mut self, e: ExprId, env: VEnv) -> VEnv {
        self.v_prune_at(e, env, 0)
    }

    /// The entries of `env` that `e` reads, where entry `i` of `env` is bound variable `i + shift` of `e`.
    fn v_prune_at(&mut self, e: ExprId, env: VEnv, shift: u32) -> VEnv {
        let range = self.st.loose_range(e);
        if range <= shift {
            return VEnv::NIL;
        }
        if range > 64 || self.vs.bad {
            return env;
        }
        let n = range - shift;
        let len = self.vs.a.env_len(env);
        if len < n {
            self.v_stop();
            return env;
        }
        let need = self.v_mask(e) >> shift;
        if len == n && need == low_bits(n) {
            return env;
        }
        let slot = prune_slot(env, n, need);
        if self.vs.prunes[slot].r != u32::MAX
            && self.vs.prunes[slot].e == env.0
            && self.vs.prunes[slot].n == n
            && self.vs.prunes[slot].m == need
        {
            return VEnv(self.vs.prunes[slot].r);
        }
        // The first `n` entries, with a hole for each entry that `e` does not read, make one new environment.
        let b = self.vs.stk.len();
        let hole = self.vs.a.hole();
        let mut i = 0;
        while i < n {
            let x = if need & (1u64 << i) != 0 {
                self.vs.a.env_get(env, i)
            } else {
                hole
            };
            self.vs.stk.push(x);
            i += 1;
        }
        let r = self.vs.a.env_of(&self.vs.stk[b..]);
        self.vs.stk.truncate(b);
        self.vs.prunes[slot].e = env.0;
        self.vs.prunes[slot].n = n;
        self.vs.prunes[slot].m = need;
        self.vs.prunes[slot].r = r.0;
        r
    }

    /// The set of the loose bound variables of `e` below 64, as a mask. A term with a loose bound variable at 64 or more gives each bit below its loose range.
    pub(crate) fn v_mask(&mut self, e: ExprId) -> u64 {
        self.v_mask_at(e, 0)
    }

    /// `v_mask` at the recursion depth `depth`. The mask of a node is made from the masks of its children, and each mask goes into the mask table, so a term that is shared is read once. Below `MASK_DEPTH`, a node gets each bit below its loose range, which is always correct.
    fn v_mask_at(&mut self, e: ExprId, depth: u32) -> u64 {
        let range = self.st.loose_range(e);
        if range == 0 {
            return 0;
        }
        if range == 1 {
            return 1;
        }
        if range > 64 {
            return FULL;
        }
        let slot = mask_slot(e);
        if self.vs.masks[slot].k == e.0 {
            return self.vs.masks[slot].v;
        }
        if depth >= MASK_DEPTH {
            return low_bits(range);
        }
        self.vs.stats.mask_walks += 1;
        let k = depth + 1;
        let m = match self.st.node(e) {
            Expr::BVar(i) => 1u64 << i,
            Expr::App(f, a) => self.v_mask_at(f, k) | self.v_mask_at(a, k),
            Expr::Lam(b) => self.v_mask_at(b.dom, k) | self.v_mask_body(b.body, range, k),
            Expr::Pi(b) => self.v_mask_at(b.dom, k) | self.v_mask_body(b.body, range, k),
            Expr::Let(l) => {
                let m = self.v_mask_at(l.ty, k) | self.v_mask_at(l.value, k);
                m | self.v_mask_body(l.body, range, k)
            }
            Expr::Proj(p) => self.v_mask_at(p.expr, k),
            _ => low_bits(range),
        };
        self.vs.masks[slot].k = e.0;
        self.vs.masks[slot].v = m;
        m
    }

    /// The mask of the binder body `body` without the variable of the binder, for a binder with the loose range `range`.
    fn v_mask_body(&mut self, body: ExprId, range: u32, depth: u32) -> u64 {
        if self.st.loose_range(body) > 64 {
            return low_bits(range);
        }
        self.v_mask_at(body, depth) >> 1
    }

    /// `apply(f, a)`: beta for a lambda, a longer spine for a neutral value. Another value makes engine V stop.
    pub fn v_apply(&mut self, f: VId, a: VId) -> VId {
        if self.vs.bad {
            return VId::NONE;
        }
        let fw = self.v_force(f);
        if self.vs.bad {
            return VId::NONE;
        }
        match self.vs.a.node(fw) {
            VNode::Lam(_, clo) => self.v_inst(clo, a),
            VNode::Neu(h, sp) => self.vs.a.mk_neu(h, sp, &[a]),
            _ => self.v_stop(),
        }
    }

    /// The body of the closure with `a` as its variable. A typed closure gives the type of its body, and engine V must infer it, so this function does not take a typed closure.
    pub(crate) fn v_inst(&mut self, clo: VClo, a: VId) -> VId {
        if clo.typed {
            return self.v_stop();
        }
        let env = if self.st.loose_range(clo.body) == 0 {
            VEnv::NIL
        } else {
            self.vs.a.push_env(clo.env, a)
        };
        self.v_eval(clo.body, env, clo.sub)
    }

    /// The projection `i` of the structure value `v`: the field if `v` is an application of the constructor with all its arguments, or a stuck projection. The weak head normal form of `v` is not taken here.
    pub(crate) fn v_proj(&mut self, sname: rulean_store::NameId, i: u32, v: VId) -> VId {
        let w = self.v_force(v);
        if self.vs.bad {
            return VId::NONE;
        }
        let field = match self.vs.a.node(w) {
            VNode::Neu(VHead::Const(c, _), sp) => self.v_ctor_field(c, sp, i),
            _ => VId::NONE,
        };
        if field != VId::NONE {
            return field;
        }
        self.vs.a.mk(VNode::Neu(
            VHead::Proj(sname, i, w),
            crate::vvalue::VSpine::NIL,
        ))
    }

    /// Argument `nparams + i` of the spine `sp` of the constructor `c`, or `VId::NONE` if `c` is not a constructor or if the spine does not have all the arguments.
    pub(crate) fn v_ctor_field(
        &mut self,
        c: rulean_store::NameId,
        sp: crate::vvalue::VSpine,
        i: u32,
    ) -> VId {
        let s = self.env.find(c);
        if s == 0 {
            return VId::NONE;
        }
        let (np, nf) = match &self.env.at(s).kind {
            ConstKind::Ctor(ci) => (ci.nparams, ci.nfields),
            _ => (0, u32::MAX),
        };
        if nf == u32::MAX || i >= nf || self.vs.a.spine_len(sp) != np + nf {
            return VId::NONE;
        }
        self.vs.a.spine_arg(sp, np + i)
    }

    /// The level `l` under the substitution `sub`.
    pub(crate) fn v_level(&mut self, l: LevelId, sub: VSub) -> LevelId {
        if sub == VSub::ID || !self.st.level_has_param(l) {
            return l;
        }
        let key = (1u64 << 62) | ((l.0 as u64) << 31) | sub.0 as u64;
        let slot = level_slot(key);
        if self.vs.lvl_k[slot] == key {
            return LevelId(self.vs.lvl_v[slot]);
        }
        let (c, ls) = self.vs.a.sub(sub);
        let s = self.env.find(c);
        if s == 0 {
            self.v_stop();
            return l;
        }
        let items = self.take_levels(ls);
        let r = level::instantiate(&mut self.st, l, &self.env.at(s).lparams, &items);
        self.give_levels(items);
        self.vs.lvl_k[slot] = key;
        self.vs.lvl_v[slot] = r.0;
        r
    }

    /// The level list `ls` under the substitution `sub`.
    pub(crate) fn v_levels(&mut self, ls: LevelListId, sub: VSub) -> LevelListId {
        if sub == VSub::ID {
            return ls;
        }
        let key = (2u64 << 62) | ((ls.0 as u64) << 31) | sub.0 as u64;
        let slot = level_slot(key);
        if self.vs.lvl_k[slot] == key {
            return LevelListId(self.vs.lvl_v[slot]);
        }
        let mut items = self.take_levels(ls);
        let mut i = 0;
        while i < items.len() {
            items[i] = self.v_level(items[i], sub);
            i += 1;
        }
        let r = self.st.level_list(&items);
        self.give_levels(items);
        self.vs.lvl_k[slot] = key;
        self.vs.lvl_v[slot] = r.0;
        r
    }
}
