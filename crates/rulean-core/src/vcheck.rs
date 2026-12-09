//! The declaration checks of engine V (spec perf/19.11).
//!
//! `v_check_value` and `v_check_type` give true if engine V accepts the check. They give false if engine V stops, and then engine R does the check. Engine V never rejects, so a gap of engine V costs time but does not change a verdict.
//!
//! The arena and the memos are kept across declarations (spec perf/19.9). They are reset when the arena is larger than the session limit of the checker (`v_session_limit`).
//!
//! The memory of engine V counts in the budget of `--max-memory` (spec perf/19.10). Engine V does not start a check when the budget does not have `V_SESSION_BYTES` free, and engine V releases all its memory when a check ends above the budget. Thus engine V never causes a memory limit error: engine R then checks the declaration in the memory that engine V released.

use alloc::vec::Vec;
use rulean_store::{Base, Expr, ExprId};

use crate::source::Source;
use crate::tc::Checker;
use crate::veval::{V_FUEL, V_WORK, VState};
use crate::vvalue::{VEnv, VId, VNode, VSub};

/// The smallest session limit: the live size of the arena of engine V above which the next declaration resets it. Engine V also starts a check only when the budget has this many bytes free. The memo arrays have a fixed largest size, so they do not count.
pub const V_SESSION_BYTES: usize = 512 << 20;
/// The largest session limit. With this limit, the session of one thread is not reset on Init and Std (spec perf/19.37).
pub const V_SESSION_MAX: usize = 2048 << 20;
/// The growth of the arena of engine V in one check above which an unfold makes engine V stop. The arena then holds the values of a unary recursion, and engine R checks the declaration.
pub const V_CHECK_BYTES: usize = 1024 << 20;

/// The session limit of each of `workers` checkers with the budget `max_memory` (spec perf/19.37). Each worker gets one eighth of its part of the budget, because the store and the environment use the most memory. The limit is at least `V_SESSION_BYTES` and at most `V_SESSION_MAX`. With no budget, the limit is `V_SESSION_MAX`.
pub fn v_session_limit(max_memory: usize, workers: usize) -> usize {
    let w = if workers == 0 { 1 } else { workers };
    let share = if max_memory == usize::MAX {
        V_SESSION_MAX
    } else {
        max_memory / 8 / w
    };
    share.clamp(V_SESSION_BYTES, V_SESSION_MAX)
}

impl<S: Source<B>, B: Base> Checker<S, B> {
    /// True if the memory of this checker and of the other checkers is above the budget less `free`.
    fn v_over(&self, free: usize) -> bool {
        self.max_memory() != usize::MAX
            && self
                .memory()
                .saturating_add(self.mem_others)
                .saturating_add(free)
                > self.max_memory()
    }

    /// Releases the arena and the tables of engine V. The counts stay.
    fn v_release(&mut self) {
        let stats = self.vs.stats;
        self.vs = VState::new();
        self.vs.stats = stats;
    }

    /// Gets engine V ready for a check: the tables are made, and a large arena is reset. It gives false if the budget does not have `V_SESSION_BYTES` free after engine V releases its memory, and then engine V does not do the check.
    fn v_begin(&mut self) -> bool {
        if self.v_over(V_SESSION_BYTES) {
            self.v_release();
            if self.v_over(V_SESSION_BYTES) {
                return false;
            }
        }
        self.vs.make_ready();
        self.vs.v_grow();
        // A shorter environment can lack a constant that a fact names. A new `scratch_gen` of the store can give an old scratch handle to a new term.
        let n = self.env.len();
        let g = self.st.scratch_gen();
        if self.vs.a.full()
            || self.vs.a.live_bytes() > self.v_session
            || n < self.vs.env_len
            || g != self.vs.scratch_gen
        {
            self.vs.reset();
        }
        self.vs.env_len = n;
        self.vs.scratch_gen = g;
        self.vs.bad = false;
        self.vs.depth = 0;
        self.vs.rdepth = 0;
        self.vs.tries = 0;
        self.vs.fuel = V_FUEL;
        self.vs.work_start = self.vs.stats.work();
        self.vs.check_end = self.vs.work_start + V_WORK;
        self.vs.work_end = self.vs.check_end;
        self.vs.bytes_end = self.vs.a.live_bytes().saturating_add(V_CHECK_BYTES);
        self.vs.check_bytes = self.vs.bytes_end;
        self.vs.stk.truncate(0);
        true
    }

    /// Ends a check of engine V and counts it. A stop of engine V leaves the memos valid, because a memo entry is written only when no stop happened before it.
    fn v_end(&mut self, ok: bool) -> bool {
        let ok = ok && !self.vs.bad;
        if ok {
            self.vs.stats.accepted += 1;
            let w = self.vs.stats.work() - self.vs.work_start;
            if w > self.vs.stats.work_hi {
                self.vs.stats.work_hi = w;
            }
        } else {
            self.vs.stats.declined += 1;
        }
        self.vs.bad = false;
        self.vs.depth = 0;
        self.vs.rdepth = 0;
        self.vs.tries = 0;
        self.vs.stk.truncate(0);
        if self.v_over(0) {
            self.v_release();
        }
        ok
    }

    /// The value check of a declaration with engine V: the type of `value` is equal to `ty`. The type `ty` is checked before.
    ///
    /// The check peels each lambda of `value` together with the pi of `ty` at the same place (spec perf/19.17). Both binders get one local, with the domain of the lambda as its type. A lambda domain that is the same term as the pi domain is not checked again, because the type check of `ty` checked it in the same context. A different domain is checked, and it is compared with the pi domain at the end. Then only the body of `value` is inferred, and its type is compared with the body of `ty`.
    pub fn v_check_value(&mut self, value: ExprId, ty: ExprId) -> bool {
        if !self.v_begin() {
            return self.v_end(false);
        }
        let mut doms: Vec<(VId, VEnv, ExprId, u32)> = Vec::new();
        let mut env = VEnv::NIL;
        let mut v = value;
        let mut t = ty;
        let mut d = 0;
        let mut peeling = true;
        while peeling && !self.vs.bad {
            match (self.st.node(v), self.st.node(t)) {
                (Expr::Lam(a), Expr::Pi(b)) => {
                    if a.dom != b.dom {
                        let s = self.v_infer(a.dom, env, VSub::ID, d, true);
                        if self.v_sort_level(s).is_none() {
                            self.v_stop();
                        }
                    }
                    let dom = self.v_eval_arg(a.dom, env, VSub::ID);
                    if a.dom != b.dom {
                        doms.push((dom, env, b.dom, d));
                    }
                    let x = self.v_local(d, dom);
                    env = self.vs.a.push_env(env, x);
                    v = a.body;
                    t = b.body;
                    d += 1;
                }
                _ => peeling = false,
            }
        }
        let tv = if self.vs.bad {
            VId::NONE
        } else {
            self.v_infer(v, env, VSub::ID, d, true)
        };
        let mut ok = !self.vs.bad;
        let mut i = 0;
        while ok && i < doms.len() {
            let (dom, e, b, k) = doms[i];
            let db = self.v_eval(b, e, VSub::ID);
            ok = !self.vs.bad && self.v_eq(dom, db, k);
            i += 1;
        }
        if ok {
            let tt = self.v_eval(t, env, VSub::ID);
            ok = !self.vs.bad && self.v_eq(tv, tt, d);
        }
        self.v_end(ok)
    }

    /// The type check of a declaration with engine V: the type of `ty` is a sort.
    pub fn v_check_type(&mut self, ty: ExprId) -> bool {
        if !self.v_begin() {
            return self.v_end(false);
        }
        let s = self.v_infer(ty, VEnv::NIL, VSub::ID, 0, true);
        let w = self.v_whnf(s);
        let mut level = None;
        if !self.vs.bad
            && let VNode::Sort(l) = self.vs.a.node(w)
        {
            level = Some(l);
        }
        let ok = self.v_end(level.is_some());
        if ok {
            self.vs.type_level = level;
        }
        ok
    }
}
