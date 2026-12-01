//! The declaration checks of engine V (spec perf/19.11).
//!
//! `v_check_value` and `v_check_type` give true if engine V accepts the check. They give false if engine V stops, and then engine R does the check. Engine V never rejects, so a gap of engine V costs time but does not change a verdict.
//!
//! The arena and the memos are kept across declarations (spec perf/19.9). They are reset when the arena is larger than `V_SESSION_BYTES`.
//!
//! The memory of engine V counts in the budget of `--max-memory` (spec perf/19.10). Engine V does not start a check when the budget does not have `V_SESSION_BYTES` free, and engine V releases all its memory when a check ends above the budget. Thus engine V never causes a memory limit error: engine R then checks the declaration in the memory that engine V released.

use rulean_store::{Base, ExprId};

use crate::source::Source;
use crate::tc::Checker;
use crate::veval::{V_FUEL, V_WORK, VState};
use crate::vvalue::{VEnv, VNode, VSub};

/// The live size of the arena of engine V above which the next declaration resets it. The memo arrays have a fixed largest size, so they do not count.
pub const V_SESSION_BYTES: usize = 512 << 20;
/// The live size of the arena of engine V above which an unfold makes engine V stop. The arena then holds the values of a unary recursion, and engine R checks the declaration.
pub const V_CHECK_BYTES: usize = 1024 << 20;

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
            || self.vs.a.live_bytes() > V_SESSION_BYTES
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
        self.vs.fuel = V_FUEL;
        self.vs.work_start = self.vs.stats.work();
        self.vs.check_end = self.vs.work_start + V_WORK;
        self.vs.work_end = self.vs.check_end;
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
        self.vs.stk.truncate(0);
        if self.v_over(0) {
            self.v_release();
        }
        ok
    }

    /// The value check of a declaration with engine V: the type of `value` is equal to `ty`. The type `ty` is checked before.
    pub fn v_check_value(&mut self, value: ExprId, ty: ExprId) -> bool {
        if !self.v_begin() {
            return self.v_end(false);
        }
        let tv = self.v_infer(value, VEnv::NIL, VSub::ID, 0, true);
        let t = self.v_eval(ty, VEnv::NIL, VSub::ID);
        let ok = !self.vs.bad && self.v_eq(tv, t, 0);
        self.v_end(ok)
    }

    /// The type check of a declaration with engine V: the type of `ty` is a sort.
    pub fn v_check_type(&mut self, ty: ExprId) -> bool {
        if !self.v_begin() {
            return self.v_end(false);
        }
        let s = self.v_infer(ty, VEnv::NIL, VSub::ID, 0, true);
        let w = self.v_whnf(s);
        let ok = !self.vs.bad && matches!(self.vs.a.node(w), VNode::Sort(_));
        self.v_end(ok)
    }
}
