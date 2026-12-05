//! The use of engine G by engine V (spec perf/19.33).
//!
//! Engine V makes a value for each step of a computation, and the values stay in the arena until its reset. A long computation on closed data then stops engine V on the bound of the arena or of the work, and engine R does the computation again with engine G. Engine G makes no value and no term, so it is the better engine for a closed computation. This module gives engine G the closed computations that engine V meets, before engine V starts them.
//!
//! There are two sites. `v_ground_origin` is a step of `v_nat_step`: a binary `Nat` operation whose source term is closed goes to engine G before engine V computes its arguments. `v_eq_ground` is a step of `v_eq_core`: a compare of a closed value with a `Bool` or `Nat` value goes to engine G, as `ground_defeq` of engine R, if engine V does not compute the value in a small bound (`v_probe`). The value becomes a term with `v_read`, which reads back only the closed parts that need no substitution.
//!
//! A result of engine G is a constructor or a literal, so the result of each site is exact. A site gives no result if engine G bails, and then engine V goes on as before.

use rulean_nat::Nat;
use rulean_store::{Base, BinderInfo, Expr, ExprId, Literal, Raw};

use crate::source::Source;
use crate::tc::Checker;
use crate::vvalue::{VEnv, VHead, VId, VNode, VSpine, VSub};

/// The largest count of value nodes that `v_read` visits for one value.
const READ_NODES: u32 = 4096;

/// The bounds of the computation of engine V before a compare goes to engine G (`v_probe`). Engine G is not faster than engine V on each closed computation: on `grind-field-kernel-cancel`, engine V computes each certificate with less than 2^19 work, and engine G uses more instructions on it than engine V.
const PROBE_WORK: u64 = 1 << 20;
const PROBE_BYTES: usize = 64 << 20;

/// The tags of the keys of the origin memo of engine V.
const TAG_ORIGIN: Raw = 0;
const TAG_TRIED: Raw = 1;

impl<S: Source<B>, B: Base> Checker<S, B> {
    /// The value of `v` from engine G, if `v` has a source term (`v_note_origin`) and engine G computes a `Bool` or a `Nat` value of the term. Engine G does not make values in the arena, so a large computation does not stop engine V on the arena bound.
    pub(crate) fn v_ground_origin(&mut self, v: VId) -> Option<VId> {
        let e = match self.vs.origin.get(Raw::from(v.0), TAG_ORIGIN) {
            Some(e) => ExprId(e),
            None => return None,
        };
        let w = match self.ground_scalar(e) {
            Some(w) => w,
            None => return None,
        };
        self.v_of_scalar(w)
    }

    /// The value of the scalar term `w` of engine G.
    fn v_of_scalar(&mut self, w: ExprId) -> Option<VId> {
        if w == self.b.e_bool_true || w == self.b.e_bool_false {
            return Some(self.v_bool(w == self.b.e_bool_true));
        }
        if w == self.b.e_nat_zero {
            return Some(self.v_nat_lit(Nat::zero()));
        }
        match self.st.node(w) {
            Expr::Lit(Literal::Nat(id)) => {
                let x = self.st.nat(id).clone();
                Some(self.v_nat_lit(x))
            }
            _ => None,
        }
    }

    /// `x =?= y` with engine G, when one side is a `Bool` or `Nat` value and the other side is a closed application of a constant. `None` in `v_try_struct`, where the compare is a guess and a stop on its bound is not a result, if the pair has another form, if engine V computes the value in the bounds of `v_probe`, if the value has no term (`v_read`), or if engine G bails. A bail is kept in the origin memo, so engine V tries each value at most one time between two resets.
    pub(crate) fn v_eq_ground(&mut self, x: VId, y: VId) -> Option<bool> {
        if self.vs.tries > 0 {
            return None;
        }
        let (s, t) = if self.v_is_scalar(x) {
            (x, y)
        } else if self.v_is_scalar(y) {
            (y, x)
        } else {
            return None;
        };
        let app =
            matches!(self.vs.a.node(t), VNode::Neu(VHead::Const(..), sp) if sp != VSpine::NIL);
        if !app || self.vs.a.is_open(t) {
            return None;
        }
        let key = Raw::from(t.0);
        if self.vs.origin.get(key, TAG_TRIED).is_some() {
            return None;
        }
        self.vs.origin.put(key, TAG_TRIED, 1);
        if self.v_probe(t) {
            return None;
        }
        let mut fuel = READ_NODES;
        let e = match self.v_read(t, &mut fuel) {
            Some(e) => e,
            None => return None,
        };
        let w = match self.ground_scalar(e) {
            Some(w) => w,
            None => return None,
        };
        let v = match self.v_of_scalar(w) {
            Some(v) => v,
            None => return None,
        };
        Some(self.v_scalar_same(v, s))
    }

    /// Engine V computes `v` with at most `PROBE_WORK` work and `PROBE_BYTES` of arena growth, and the result is true if engine V did not stop on these bounds. A stop on these bounds is not a stop of the check: the state of engine V goes back to the state before the probe, as after a stop of `v_try_struct`. The bounds of the probe replace the bound of an enclosing retry, and the work of the probe counts in the work of the check.
    fn v_probe(&mut self, v: VId) -> bool {
        let end = self.vs.work_end;
        let bytes = self.vs.bytes_end;
        let cap = self.vs.stats.work() + PROBE_WORK;
        self.vs.work_end = if cap < self.vs.check_end {
            cap
        } else {
            self.vs.check_end
        };
        let bcap = self.vs.a.live_bytes() + PROBE_BYTES;
        if bcap < bytes {
            self.vs.bytes_end = bcap;
        }
        let depth = self.vs.depth;
        let rdepth = self.vs.rdepth;
        let n = self.vs.stk.len();
        let _ = self.v_whnf(v);
        let hit =
            self.vs.stats.work() > self.vs.work_end || self.vs.a.live_bytes() > self.vs.bytes_end;
        self.vs.work_end = end;
        self.vs.bytes_end = bytes;
        if self.vs.bad && hit {
            // A memo entry is written only when no stop happened before it, so the memos stay valid.
            self.vs.bad = false;
            self.vs.depth = depth;
            self.vs.rdepth = rdepth;
            self.vs.stk.truncate(n);
            return false;
        }
        true
    }

    /// True if `v` is `Bool.true`, `Bool.false` or a `Nat` literal.
    fn v_is_scalar(&mut self, v: VId) -> bool {
        match self.vs.a.node(v) {
            VNode::Neu(VHead::Const(c, _), sp) if sp == VSpine::NIL => {
                c == self.b.bool_true || c == self.b.bool_false || c == self.b.nat_zero
            }
            VNode::Lit(Literal::Nat(_)) | VNode::Big(_) => true,
            _ => false,
        }
    }

    /// True if the scalar values `a` and `b` are the same constructor or the same literal.
    fn v_scalar_same(&mut self, a: VId, b: VId) -> bool {
        if a == b {
            return true;
        }
        match (self.v_nat_of(a), self.v_nat_of(b)) {
            (Some(p), Some(q)) => {
                let zero = Nat::zero();
                self.v_nat_ref(p, &zero) == self.v_nat_ref(q, &zero)
            }
            _ => false,
        }
    }

    /// A term with the value `v`, if `v` is closed and each part of `v` reads back with no substitution: a constant applied to such values, a projection of such a value, a literal, a sort, or a binder whose closure has the empty environment and the identity substitution. The binders of the term have no names, which the value does not keep and which no step reads. `fuel` bounds the count of nodes.
    fn v_read(&mut self, v: VId, fuel: &mut u32) -> Option<ExprId> {
        if *fuel == 0 {
            return None;
        }
        *fuel -= 1;
        match self.vs.a.node(v) {
            VNode::Sort(l) => Some(self.st.mk_sort(l)),
            VNode::Small(lo, hi) => {
                let x = Nat::from_u64(u64::from(hi) << 32 | u64::from(lo));
                Some(self.mk_nat(x))
            }
            VNode::Lit(Literal::Nat(n)) => Some(self.st.mk_nat_lit(n)),
            VNode::Lit(Literal::Str(s)) => Some(self.st.mk_str_lit(s)),
            VNode::Big(i) => {
                let x = self.vs.a.big_nat(i).clone();
                Some(self.mk_nat(x))
            }
            VNode::Susp(e, _, sub) => {
                if sub == VSub::ID && !crate::expr::has_loose_bvars(&self.st, e) {
                    Some(e)
                } else {
                    None
                }
            }
            VNode::Pi(d, clo) | VNode::Lam(d, clo) => {
                if clo.typed || clo.env != VEnv::NIL || clo.sub != VSub::ID {
                    return None;
                }
                let dom = match self.v_read(d, fuel) {
                    Some(t) => t,
                    None => return None,
                };
                let anon = self.st.anon();
                if matches!(self.vs.a.node(v), VNode::Pi(..)) {
                    Some(self.st.mk_pi(anon, BinderInfo::Default, dom, clo.body))
                } else {
                    Some(self.st.mk_lam(anon, BinderInfo::Default, dom, clo.body))
                }
            }
            VNode::Neu(h, sp) => {
                let mut f = match h {
                    VHead::Const(c, ls) => self.st.mk_const(c, ls),
                    VHead::Proj(n, i, s) => match self.v_read(s, fuel) {
                        Some(t) => self.st.mk_proj(n, i, t),
                        None => return None,
                    },
                    VHead::Local(..) => return None,
                };
                let n = self.vs.a.spine_len(sp);
                let mut i = 0;
                let mut ok = true;
                while ok && i < n {
                    let a = self.vs.a.spine_arg(sp, i);
                    match self.v_read(a, fuel) {
                        Some(t) => f = self.st.mk_app(f, t),
                        None => ok = false,
                    }
                    i += 1;
                }
                if ok { Some(f) } else { None }
            }
            VNode::Hole => None,
        }
    }
}
