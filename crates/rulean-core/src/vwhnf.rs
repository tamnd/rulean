//! Reduction of engine V (spec perf/19.7).
//!
//! `v_whnf_core(v)` does the steps that need no delta: the force of a `Susp` node, the unfold of a `let` local at the head, and the projection of a constructor application. Beta is done by `v_apply`, so a value never has a lambda at the head of a spine. `v_whnf(v)` also does delta. Each result goes into the memo slot of the value.
//!
//! The iota, quotient, `Nat` and `String` rules are in `vreduce`. A value that needs a rule that engine V does not have stays stuck. The equality of engine V then gives false, and the other engine checks the declaration.

use rulean_store::Base;

use crate::source::Source;
use crate::tc::Checker;
use crate::vcheck::V_CHECK_BYTES;
use crate::veval::{V_MAX_DEPTH, V_RED_DEPTH};
use crate::vvalue::{Slot, VEnv, VHead, VId, VNode, VSpine, VSub};

impl<S: Source<B>, B: Base> Checker<S, B> {
    /// `f` applied to each argument of the spine `sp`, the first argument first.
    pub(crate) fn v_apply_spine(&mut self, f: VId, sp: VSpine) -> VId {
        let b = self.vs.stk.len();
        let n = self.vs.a.spine_push_args(sp, &mut self.vs.stk);
        let r = self.v_apply_stk(f, b, n);
        self.vs.stk.truncate(b);
        r
    }

    /// The weak head normal form of `v` without delta.
    pub fn v_whnf_core(&mut self, v: VId) -> VId {
        let v = self.v_force(v);
        if self.vs.bad {
            return VId::NONE;
        }
        let m = self.vs.a.memo(v, Slot::WhnfCore);
        if m != VId::NONE {
            return m;
        }
        if self.vs.depth >= V_MAX_DEPTH || self.vs.rdepth >= V_RED_DEPTH {
            return self.v_stop_at(45);
        }
        self.vs.depth += 1;
        self.vs.rdepth += 1;
        let w = self.v_whnf_core_loop(v);
        self.vs.depth -= 1;
        self.vs.rdepth -= 1;
        w
    }

    /// The steps of `v_whnf_core` on `v`, which has no memo entry.
    fn v_whnf_core_loop(&mut self, v: VId) -> VId {
        let mut w = v;
        let mut going = true;
        while going && !self.vs.bad {
            let step = self.v_core_step(w);
            if step == VId::NONE {
                going = false;
            } else {
                w = self.v_force(step);
            }
        }
        if self.vs.bad {
            return VId::NONE;
        }
        self.vs.a.set_memo(v, Slot::WhnfCore, w);
        w
    }

    /// One step of `v_whnf_core`, or `VId::NONE` if `v` is in weak head normal form without delta.
    fn v_core_step(&mut self, v: VId) -> VId {
        match self.vs.a.node(v) {
            VNode::Neu(VHead::Local(_, _, val), sp) => {
                if val == VId::NONE {
                    VId::NONE
                } else {
                    self.v_apply_spine(val, sp)
                }
            }
            VNode::Neu(VHead::Proj(_, i, w), sp) => {
                let ww = self.v_whnf_core(w);
                self.v_proj_step(i, ww, sp)
            }
            VNode::Neu(VHead::Const(c, ls), sp) => self.v_iota(c, ls, sp),
            _ => VId::NONE,
        }
    }

    /// The field `i` of the structure value `w` applied to `sp`, or `VId::NONE` if `w` is not a constructor application.
    fn v_proj_step(&mut self, i: u32, w: VId, sp: VSpine) -> VId {
        if self.vs.bad {
            return VId::NONE;
        }
        // A string literal becomes its constructor form, as in `reduce_proj_core` of engine R.
        let w = self.v_str_whnf(w);
        if self.vs.bad {
            return VId::NONE;
        }
        let f = match self.vs.a.node(w) {
            VNode::Neu(VHead::Const(c, _), csp) => self.v_ctor_field(c, csp, i),
            _ => VId::NONE,
        };
        if f == VId::NONE {
            return VId::NONE;
        }
        self.v_apply_spine(f, sp)
    }

    /// The unfold of the constant at the head of `v`, or `VId::NONE` if the head is not a definition or a theorem with the right number of levels.
    pub(crate) fn v_unfold(&mut self, v: VId) -> VId {
        let (c, ls, sp) = match self.vs.a.node(v) {
            VNode::Neu(VHead::Const(c, ls), sp) => (c, ls, sp),
            _ => return VId::NONE,
        };
        let m = self.vs.a.memo(v, Slot::Unfold);
        if m != VId::NONE {
            return m;
        }
        let body = self.v_delta_body(c, ls);
        if body == VId::NONE {
            return VId::NONE;
        }
        // The fuel, the work count and the size of the arena bound the work of one check.
        if self.v_spent() {
            return VId::NONE;
        }
        if self.vs.fuel == 0 || self.vs.a.live_bytes() > V_CHECK_BYTES {
            self.vs.stats.fuel_stops += 1;
            return self.v_stop_at(46);
        }
        self.vs.fuel -= 1;
        self.vs.stats.unfolds += 1;
        let r = self.v_apply_spine(body, sp);
        if !self.vs.bad && r != VId::NONE {
            self.vs.a.set_memo(v, Slot::Unfold, r);
        }
        r
    }

    /// The value of the body of the definition or theorem `c` with the levels `ls`, or `VId::NONE`.
    pub(crate) fn v_delta_body(
        &mut self,
        c: rulean_store::NameId,
        ls: rulean_store::LevelListId,
    ) -> VId {
        let s = self.env.find(c);
        if s == 0 {
            return VId::NONE;
        }
        let info = self.env.at(s);
        let value = match info.value() {
            Some(x) => x,
            None => {
                self.note_lazy(s);
                return VId::NONE;
            }
        };
        let np = info.lparams.len();
        if self.st.level_list_items(ls).len() != np {
            return VId::NONE;
        }
        let sub = self.v_sub_of(c, ls, np);
        self.v_eval(value, VEnv::NIL, sub)
    }

    /// The substitution of the levels `ls` for the `np` level parameters of `c`.
    pub(crate) fn v_sub_of(
        &mut self,
        c: rulean_store::NameId,
        ls: rulean_store::LevelListId,
        np: usize,
    ) -> VSub {
        if np == 0 {
            VSub::ID
        } else {
            self.vs.a.mk_sub(c, ls)
        }
    }

    /// The weak head normal form of `v`.
    pub fn v_whnf(&mut self, v: VId) -> VId {
        let v = self.v_force(v);
        if self.vs.bad {
            return VId::NONE;
        }
        let m = self.vs.a.memo(v, Slot::Whnf);
        if m != VId::NONE {
            return m;
        }
        if self.vs.depth >= V_MAX_DEPTH || self.vs.rdepth >= V_RED_DEPTH {
            return self.v_stop_at(47);
        }
        if self.v_spent() {
            return VId::NONE;
        }
        self.vs.depth += 1;
        self.vs.rdepth += 1;
        let w = self.v_whnf_loop(v);
        self.vs.depth -= 1;
        self.vs.rdepth -= 1;
        w
    }

    /// The steps of `v_whnf` on `v`, which has no memo entry.
    fn v_whnf_loop(&mut self, v: VId) -> VId {
        let mut w = self.v_whnf_core(v);
        let mut going = true;
        while going && !self.vs.bad {
            let nv = self.v_nat_step(w);
            if nv != VId::NONE {
                w = nv;
                going = false;
            } else if self.v_nat_folded(w) {
                // A derivation keeps an open `Nat` operation folded (spec perf/21).
                going = false;
            } else {
                going = self.v_delta_step(&mut w);
            }
        }
        if self.vs.bad {
            return VId::NONE;
        }
        self.vs.a.set_memo(v, Slot::Whnf, w);
        w
    }

    /// One delta step of `v_whnf` on `w`, or the projection of a structure that reduces with delta. False if no step applies. The derived rule of the head comes first (spec perf/21), and the unfold is the step when no rule fires.
    fn v_delta_step(&mut self, w: &mut VId) -> bool {
        let f = self.v_rule(*w);
        if f != VId::NONE {
            *w = self.v_whnf_core(f);
            return true;
        }
        if self.vs.bad {
            return false;
        }
        let u = self.v_unfold(*w);
        if u != VId::NONE {
            *w = self.v_whnf_core(u);
            return true;
        }
        let p = self.v_proj_whnf(*w);
        if p == VId::NONE {
            return false;
        }
        *w = self.v_whnf_core(p);
        true
    }

    /// A stuck projection whose structure reduces to a constructor application with delta: the field applied to the spine. Else `VId::NONE`.
    pub(crate) fn v_proj_whnf(&mut self, v: VId) -> VId {
        match self.vs.a.node(v) {
            VNode::Neu(VHead::Proj(_, i, w), sp) => {
                let ww = self.v_whnf(w);
                self.v_proj_step(i, ww, sp)
            }
            _ => VId::NONE,
        }
    }
}
