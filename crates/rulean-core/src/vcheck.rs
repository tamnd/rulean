//! The declaration checks of engine V (spec perf/19.11).
//!
//! `v_check_value` and `v_check_type` give true if engine V accepts the check. They give false if engine V stops, and then engine R does the check. Engine V never rejects, so a gap of engine V costs time but does not change a verdict.
//!
//! The arena and the memos are kept across declarations (spec perf/19.9). They are reset when the arena is larger than `V_SESSION_BYTES`.

use rulean_store::{Base, ExprId};

use crate::source::Source;
use crate::tc::Checker;
use crate::veval::V_FUEL;
use crate::vvalue::{VEnv, VNode, VSub};

/// The live size of the arena of engine V above which the next declaration resets it. The memo arrays have a fixed largest size, so they do not count.
pub const V_SESSION_BYTES: usize = 512 << 20;
/// The live size of the arena of engine V above which an unfold makes engine V stop. The arena then holds the values of a unary recursion, and engine R checks the declaration.
pub const V_CHECK_BYTES: usize = 2 * V_SESSION_BYTES;

impl<S: Source<B>, B: Base> Checker<S, B> {
    /// Gets engine V ready for a check: the tables are made, and a large arena is reset.
    fn v_begin(&mut self) {
        self.vs.make_ready();
        self.vs.v_grow();
        // A shorter environment can lack a constant that a fact names.
        let n = self.env.len();
        if self.vs.a.full() || self.vs.a.live_bytes() > V_SESSION_BYTES || n < self.vs.env_len {
            self.vs.reset();
        }
        self.vs.env_len = n;
        self.vs.bad = false;
        self.vs.depth = 0;
        self.vs.rdepth = 0;
        self.vs.fuel = V_FUEL;
        self.vs.stk.truncate(0);
    }

    /// Ends a check of engine V and counts it. A stop of engine V leaves the memos valid, because a memo entry is written only when no stop happened before it.
    fn v_end(&mut self, ok: bool) -> bool {
        let ok = ok && !self.vs.bad;
        if ok {
            self.vs.stats.accepted += 1;
        } else {
            self.vs.stats.declined += 1;
        }
        self.vs.bad = false;
        self.vs.depth = 0;
        self.vs.rdepth = 0;
        self.vs.stk.truncate(0);
        ok
    }

    /// The value check of a declaration with engine V: the type of `value` is equal to `ty`. The type `ty` is checked before.
    pub fn v_check_value(&mut self, value: ExprId, ty: ExprId) -> bool {
        self.v_begin();
        let tv = self.v_infer(value, VEnv::NIL, VSub::ID, 0, true);
        let t = self.v_eval(ty, VEnv::NIL, VSub::ID);
        let ok = !self.vs.bad && self.v_eq(tv, t, 0);
        self.v_end(ok)
    }

    /// The type check of a declaration with engine V: the type of `ty` is a sort.
    pub fn v_check_type(&mut self, ty: ExprId) -> bool {
        self.v_begin();
        let s = self.v_infer(ty, VEnv::NIL, VSub::ID, 0, true);
        let w = self.v_whnf(s);
        let ok = !self.vs.bad && matches!(self.vs.a.node(w), VNode::Sort(_));
        self.v_end(ok)
    }
}
