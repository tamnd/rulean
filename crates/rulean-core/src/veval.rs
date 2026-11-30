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
use rulean_store::{Base, Expr, ExprId, Kind, LevelId, LevelListId, Raw};

use crate::env::ConstKind;
use crate::level;
use crate::source::Source;
use crate::tc::Checker;
use crate::vvalue::{Slot, VArena, VClo, VEnv, VHead, VId, VNode, VSub};

/// The log2 of the number of entries of the eval memo and the infer memo, at the start and at most. The memos start small, so a small export does not pay for large tables, and they grow when they fill (`v_grow`).
const EVAL_BITS_START: u32 = 12;
const EVAL_BITS_MAX: u32 = 20;
/// The log2 of the number of entries of the equality cache, at the start and at most.
const EQ_BITS_START: u32 = 10;
const EQ_BITS_MAX: u32 = 18;
/// The log2 of the number of entries of the mask table.
const MASK_BITS: u32 = 16;
/// The log2 of the number of entries of the prune memo.
const PRUNE_BITS: u32 = 14;
/// The log2 of the number of entries of the level memo.
const LEVEL_BITS: u32 = 14;
/// The largest recursion depth of `v_mask`. A deeper node gets the full mask, which is always correct.
const MASK_DEPTH: u32 = 512;
/// The largest recursion depth of engine V. A deeper term makes engine V stop, and engine R checks the declaration.
pub const V_MAX_DEPTH: u32 = 2048;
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
    }
}

/// The state of engine V of one checker: the arena, the memos and the scratch stack.
#[derive(Clone, Debug, Default)]
pub struct VState {
    pub a: VArena,
    /// The eval memo. An entry is free if its value is `u32::MAX`.
    memo_t: Vec<Raw>,
    memo_e: Vec<u32>,
    memo_s: Vec<u32>,
    memo_v: Vec<u32>,
    /// The masks of the terms, at the key of the term. An entry is free if its key is `Raw::MAX`.
    mask_k: Vec<Raw>,
    mask_v: Vec<u64>,
    /// The prune memo: the result of `v_prune_at` at the key (environment, number of entries, mask). An entry is free if its result is `u32::MAX`.
    pr_e: Vec<u32>,
    pr_n: Vec<u32>,
    pr_m: Vec<u64>,
    pr_r: Vec<u32>,
    /// The level memo, at the key (tag, level or list, substitution). A tag of 1 is a level and a tag of 2 is a level list. An entry is free if its key is 0.
    lvl_k: Vec<u64>,
    lvl_v: Vec<u32>,
    /// The infer memo, at the same key as the eval memo. `it_c` is 0 for a result of the infer mode, and the check key (`v_check_key`) for a result of the check mode. An entry is free if its value is `u32::MAX`.
    pub(crate) it_t: Vec<Raw>,
    pub(crate) it_e: Vec<u32>,
    pub(crate) it_s: Vec<u32>,
    pub(crate) it_v: Vec<u32>,
    pub(crate) it_c: Vec<u32>,
    /// The equality cache, at the key (smaller handle, larger handle). `eq_r` is 1 for equal, 2 for not proved equal, and 0 for a free entry.
    pub(crate) eq_a: Vec<u32>,
    pub(crate) eq_b: Vec<u32>,
    pub(crate) eq_r: Vec<u8>,
    /// A stack of values. A function that pushes values removes them before it returns.
    pub(crate) stk: Vec<VId>,
    /// True after engine V stopped. Each function then returns at once.
    pub bad: bool,
    pub(crate) depth: u32,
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
    pub stats: VStats,
}

impl VState {
    /// A state with no tables. `v_ready` makes the tables at the first use, so a checker that does not use engine V does not pay for them.
    pub fn new() -> VState {
        VState::default()
    }

    /// True if the tables are made.
    fn ready(&self) -> bool {
        !self.memo_v.is_empty()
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
        self.mask_k = Vec::with_capacity(m);
        self.mask_v = Vec::with_capacity(m);
        i = 0;
        while i < m {
            self.mask_k.push(Raw::MAX);
            self.mask_v.push(0);
            i += 1;
        }
        let p = 1usize << PRUNE_BITS;
        self.pr_e = Vec::with_capacity(p);
        self.pr_n = Vec::with_capacity(p);
        self.pr_m = Vec::with_capacity(p);
        self.pr_r = Vec::with_capacity(p);
        i = 0;
        while i < p {
            self.pr_e.push(0);
            self.pr_n.push(0);
            self.pr_m.push(0);
            self.pr_r.push(u32::MAX);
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
        self.memo_t = Vec::with_capacity(n);
        self.memo_e = Vec::with_capacity(n);
        self.memo_s = Vec::with_capacity(n);
        self.memo_v = Vec::with_capacity(n);
        self.it_t = Vec::with_capacity(n);
        self.it_e = Vec::with_capacity(n);
        self.it_s = Vec::with_capacity(n);
        self.it_v = Vec::with_capacity(n);
        self.it_c = Vec::with_capacity(n);
        let mut i = 0;
        while i < n {
            self.memo_t.push(0);
            self.memo_e.push(0);
            self.memo_s.push(0);
            self.memo_v.push(u32::MAX);
            self.it_t.push(0);
            self.it_e.push(0);
            self.it_s.push(0);
            self.it_v.push(u32::MAX);
            self.it_c.push(0);
            i += 1;
        }
    }

    /// Makes the equality cache with `2^bits` free entries.
    fn alloc_eq(&mut self, bits: u32) {
        let q = 1usize << bits;
        self.eq_bits = bits;
        self.eq_fills = 0;
        self.eq_a = Vec::with_capacity(q);
        self.eq_b = Vec::with_capacity(q);
        self.eq_r = Vec::with_capacity(q);
        let mut i = 0;
        while i < q {
            self.eq_a.push(0);
            self.eq_b.push(0);
            self.eq_r.push(0);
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

    /// Removes all values and the memo entries that refer to values. The masks and the levels do not refer to values, so they stay.
    pub fn reset(&mut self) {
        self.a.reset();
        let mut i = 0;
        while i < self.memo_v.len() {
            self.memo_v[i] = u32::MAX;
            self.it_v[i] = u32::MAX;
            i += 1;
        }
        i = 0;
        while i < self.eq_r.len() {
            self.eq_r[i] = 0;
            i += 1;
        }
        i = 0;
        while i < self.pr_r.len() {
            self.pr_r[i] = u32::MAX;
            i += 1;
        }
        self.stk.truncate(0);
        self.bad = false;
        self.depth = 0;
        self.cut_hi = 0;
        self.env_len = 0;
        self.stats.resets += 1;
    }

    /// The bytes of the arena and the tables.
    pub fn bytes(&self) -> usize {
        self.a.bytes()
            + self.memo_v.capacity() * (core::mem::size_of::<Raw>() + 12)
            + self.it_v.capacity() * (core::mem::size_of::<Raw>() + 16)
            + self.eq_r.capacity() * 9
            + self.mask_k.capacity() * (core::mem::size_of::<Raw>() + 8)
            + self.pr_r.capacity() * 20
            + self.lvl_k.capacity() * 12
    }
}

pub(crate) fn eval_slot(e: ExprId, env: VEnv, sub: VSub, bits: u32) -> usize {
    let h = hash::mix_raw(hash::mix(hash::mix(0x61, env.0), sub.0), e.0);
    (hash::finish(h) >> (32 - bits)) as usize
}

pub(crate) fn eq_slot(a: VId, b: VId, bits: u32) -> usize {
    (hash::finish(hash::mix(hash::mix(0x64, a.0), b.0)) >> (32 - bits)) as usize
}

fn mask_slot(e: ExprId) -> usize {
    (hash::finish(hash::mix_raw(0x62, e.0)) >> (32 - MASK_BITS)) as usize
}

fn prune_slot(env: VEnv, n: u32, need: u64) -> usize {
    let h = hash::mix(hash::mix(hash::word64(0x65, need), n), env.0);
    (hash::finish(h) >> (32 - PRUNE_BITS)) as usize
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
        // An atom reads no memo.
        if is_atom(e.kind()) {
            return self.v_eval_node(e, env, sub);
        }
        if self.vs.depth >= V_MAX_DEPTH {
            return self.v_stop();
        }
        // The key holds only the entries that the term reads, so a closed term has one memo entry.
        let env = self.v_env_of(e, env);
        let slot = eval_slot(e, env, sub, self.vs.eval_bits);
        if self.vs.memo_v[slot] != u32::MAX
            && self.vs.memo_t[slot] == e.0
            && self.vs.memo_e[slot] == env.0
            && self.vs.memo_s[slot] == sub.0
        {
            self.vs.stats.eval_hits += 1;
            return VId(self.vs.memo_v[slot]);
        }
        self.vs.stats.evals += 1;
        self.vs.depth += 1;
        let r = self.v_eval_node(e, env, sub);
        self.vs.depth -= 1;
        if !self.vs.bad {
            self.vs.eval_fills += 1;
            self.vs.memo_t[slot] = e.0;
            self.vs.memo_e[slot] = env.0;
            self.vs.memo_s[slot] = sub.0;
            self.vs.memo_v[slot] = r.0;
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
            Expr::App(f, a) => {
                let vf = self.v_eval(f, env, sub);
                let va = if self.v_reads_arg(vf) {
                    self.v_eval_arg(a, env, sub)
                } else {
                    self.vs.stats.skipped_args += 1;
                    self.vs.a.hole()
                };
                self.v_apply(vf, va)
            }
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

    /// True if `apply(f, a)` can read `a`: `f` is not a lambda whose body does not read its variable.
    fn v_reads_arg(&mut self, f: VId) -> bool {
        if self.vs.bad {
            return false;
        }
        match self.vs.a.node(f) {
            VNode::Lam(_, clo) => self.v_mask(clo.body) & 1 != 0,
            _ => true,
        }
    }

    /// The value of an argument, a `let` value or a domain. A term that is not an atom becomes a `Susp` node.
    pub(crate) fn v_eval_arg(&mut self, e: ExprId, env: VEnv, sub: VSub) -> VId {
        if is_atom(e.kind()) {
            return self.v_eval(e, env, sub);
        }
        let env = if self.st.is_closed(e) { VEnv::NIL } else { env };
        self.vs.a.mk(VNode::Susp(e, env, sub))
    }

    /// The closure of the binder body `body` in `env`, with the environment pruned (spec perf/19.5).
    pub(crate) fn v_closure(&mut self, body: ExprId, env: VEnv, sub: VSub) -> VClo {
        let env = self.v_prune(body, env);
        VClo {
            body,
            env,
            sub,
            typed: false,
        }
    }

    /// The environment of the binder body `body`: the entries of `env` that `body` reads, with a hole for each other entry, up to the last entry that `body` reads. Bound variable 0 of the body is the variable of the binder, so entry `i` of `env` is bound variable `i + 1` of the body.
    pub(crate) fn v_prune(&mut self, body: ExprId, env: VEnv) -> VEnv {
        self.v_prune_at(body, env, 1)
    }

    /// The environment of the term `e`: the entries of `env` that `e` reads, with a hole for each other entry, up to the last entry that `e` reads (spec perf/19.5). The memo key of `v_eval` and `v_infer` holds this environment, so a term that is reached under two contexts that differ only in entries that the term does not read has one memo entry.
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
        if self.vs.pr_r[slot] != u32::MAX
            && self.vs.pr_e[slot] == env.0
            && self.vs.pr_n[slot] == n
            && self.vs.pr_m[slot] == need
        {
            return VEnv(self.vs.pr_r[slot]);
        }
        // Read the first `n` entries, then build the new list from the last entry to the first.
        let b = self.vs.stk.len();
        let mut p = env;
        let mut i = 0;
        while i < n {
            let x = self.vs.a.env_head(p);
            self.vs.stk.push(x);
            p = self.vs.a.env_tail(p);
            i += 1;
        }
        let mut r = VEnv::NIL;
        let mut k = n;
        while k > 0 {
            k -= 1;
            let x = if need & (1u64 << k) != 0 {
                self.vs.stk[b + k as usize]
            } else {
                self.vs.a.hole()
            };
            r = self.vs.a.push_env(r, x);
        }
        self.vs.stk.truncate(b);
        self.vs.pr_e[slot] = env.0;
        self.vs.pr_n[slot] = n;
        self.vs.pr_m[slot] = need;
        self.vs.pr_r[slot] = r.0;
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
        if self.vs.mask_k[slot] == e.0 {
            return self.vs.mask_v[slot];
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
        self.vs.mask_k[slot] = e.0;
        self.vs.mask_v[slot] = m;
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
            VNode::Neu(h, sp) => {
                let sp2 = self.vs.a.push_spine(sp, a);
                self.vs.a.mk(VNode::Neu(h, sp2))
            }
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
        // The spine has the last argument first.
        let mut s = sp;
        let mut k = np + nf - 1;
        while k > np + i {
            s = self.vs.a.spine_prefix(s);
            k -= 1;
        }
        self.vs.a.spine_last(s)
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
