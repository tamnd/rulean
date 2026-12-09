//! The derived rules of engine V (spec perf/21).
//!
//! A definition that `v_whnf` unfolds `D_HOT` times gets a derived rule. Engine V applies the value of the definition to fresh locals (the slots), computes the weak head normal form, and finds the slot that a recursor waits on. Engine V then splits that slot on each constructor of the inductive type, with fresh slots for the parameters and the fields, and repeats. The result is a tree: each inner node tests the constructor of one argument, and each leaf is a weak head normal form that has the slots in it.
//!
//! A fire of the rule computes the weak head normal form of the tested arguments, follows the tree, and puts the arguments in place of the slots of the leaf. Reduction commutes with substitution, so the result is a reduct of the call. A fire that does not reach a leaf gives `VId::NONE`, and engine V unfolds the definition as before.
//!
//! A slot has no type, so a derivation does not use a rule that needs the type of an open value: the K rule and the eta rule of a structure skip an open major premise, and a `Nat` operation on an open value stays folded. The leaf is then a value with fewer steps done, and it is still a reduct of the call. A rule fires only in the delta step of `v_whnf`, and not in the lazy delta of the equality, so the order of the unfolds of the equality does not change.

use alloc::vec::Vec;
use rulean_nat::Nat;
use rulean_store::{Base, LevelListId, NameId};

use crate::env::ConstKind;
use crate::pin::PIN_NAT;
use crate::source::Source;
use crate::tc::Checker;
use crate::vreduce::NRef;
use crate::vvalue::{VClo, VEnv, VHead, VId, VNode, VSpine};

/// The count of unfolds of a definition in `v_whnf` after which engine V derives a rule for it.
const D_HOT: u32 = 32;
/// The largest number of derived rules of one arena. It is the number of entries of the table of the hot definitions, so a rule is never lost for lack of space in the table of the rules (spec perf/21.7).
const D_MAX_RULES: usize = 1 << D_HOT_BITS;
/// The work bound of one derivation.
const D_BUDGET: u64 = 1 << 16;
/// The largest arity of a definition with a derived rule.
const D_MAX_ARITY: u32 = 16;
/// The largest depth of the splits of a rule.
const D_MAX_SPLITS: u32 = 3;
/// The largest number of constructors of a split.
const D_MAX_CTORS: usize = 8;
/// The largest number of nodes of a rule.
const D_MAX_NODES: usize = 64;
/// The largest number of open values of a leaf.
const D_TEMPLATE: u32 = 256;
/// The largest number of steps of the search for the slot that a recursor waits on.
const D_BLOCKER: u32 = 8;
/// The log2 of the size of the table of the hot definitions.
const D_HOT_BITS: u32 = 12;
/// The depth of the first slot. It is larger than `V_TYPE_DEPTH`, so a slot is not a local of a check or of a type.
const D_DEPTH: u32 = 1 << 28;
/// The largest number of slots of one arena.
const D_MAX_SLOTS: u32 = 1 << 26;
/// The node index of a failed derivation.
const D_FAIL: u32 = u32::MAX;
/// The largest number of calls that a derivation compares with a leaf to find a call of the rule again.
const D_MAX_AGAIN: u32 = 8;
/// The count of fires of a rule after which engine V derives it again with the `Again` nodes. A rule that fires less does not pay for the calls of the test.
const D_AGAIN_HOT: u32 = 128;
/// The largest `Nat` literal that keeps its literal less one in `pred`.
const D_PRED: u64 = 1 << 12;

/// An entry of the table of the hot definitions. `c` is the name handle plus 1, or 0 for a free entry. `rule` is 0 if no derivation was done yet, 1 if the derivation failed, and the rule index plus 2 else.
#[derive(Clone, Copy, Debug, Default)]
pub struct DHot {
    c: u32,
    ls: u32,
    count: u32,
    rule: u32,
}

/// A derived rule: the definition with its levels, the arity, the depth of the first slot, the size of its frame and the root node. The position of a slot is its index on the path from the root to its node, and the depth of the slot is `d0` plus its position. So the branches of a split use the same positions and the same depths, a template has only the slots of its path, and a frame has one entry for each position, from `d0` to `d0 + nframe - 1`.
#[derive(Clone, Copy, Debug)]
pub struct DRule {
    c: NameId,
    ls: LevelListId,
    arity: u32,
    d0: u32,
    nframe: u32,
    root: u32,
    /// The count of fires, up to `D_AGAIN_HOT`.
    fires: u32,
    /// True if the rule gets no second derivation: it has its `Again` nodes, a derivation with them gave no `Again` node, or no node of its first derivation waits on a field.
    again: bool,
}

/// A node of a derived rule.
#[derive(Clone, Copy, Debug)]
pub enum DNode {
    /// A leaf with its template.
    Leaf(VId),
    /// A leaf with a template that is too large. A fire stops here.
    NoLeaf,
    /// A test of the bound slot at the position, with the first branch and the number of branches.
    Split(u32, u32, u32),
    /// A leaf that is the weak head normal form of a call of the rule again. The index is the first entry of the slot positions of the arguments of the call in `again`. A fire binds these arguments and starts again at the root.
    Again(u32),
}

/// A branch of a split: the constructor, its levels, its number of arguments (parameters and fields), the position of the slot of its first argument, and the next node.
#[derive(Clone, Copy, Debug)]
pub struct DBranch {
    ctor: NameId,
    ls: LevelListId,
    nargs: u32,
    p0: u32,
    node: u32,
}

/// A slot of a derivation: its local, and the constructor head with the index, the number of its argument slots and the number of its parameters if the slot is split. `head` is `VId::NONE` for a slot that is not split.
#[derive(Clone, Copy, Debug)]
pub struct DSlot {
    local: VId,
    head: VId,
    k: u32,
    n: u32,
    np: u32,
}

/// A fire that runs: the start of its frame, the depth of the first slot of its rule and the size of the frame.
#[derive(Clone, Copy, Debug)]
pub struct DFire {
    base: u32,
    d0: u32,
    n: u32,
}

/// The tables of the derived rules. The arena reset clears them, because the leaves are values of the arena.
#[derive(Clone, Debug, Default)]
pub struct DTables {
    hot: Vec<DHot>,
    rules: Vec<DRule>,
    nodes: Vec<DNode>,
    branches: Vec<DBranch>,
    slots: Vec<DSlot>,
    /// The slot positions of the arguments of the `Again` nodes.
    again: Vec<u32>,
    /// The largest number of slots on a path of the derivation that runs now.
    path: u32,
    /// The value of the literal `n` at the index `n`, for the literals less one of the guards up to `D_PRED`. The entry is `VId::NONE` until a guard makes it.
    pred: Vec<VId>,
    /// The definition and the levels of the derivation that runs now, if it looks for `Again` nodes.
    cur: Option<(NameId, LevelListId)>,
    /// True if the first derivation that runs now has a node under a split that waits on a field.
    maybe: bool,
    /// The frames of the fires that run now, with one entry for each position of the rule. A fire reads only the positions of the path to its node, and it writes them before it reads them, so a frame needs no clear. The array keeps its entries after a fire.
    frame: Vec<VId>,
    /// The end of the frames of the fires that run now.
    top: u32,
    /// The first depth after the slots of all rules, less `D_DEPTH`.
    next: u32,
    /// The depth of the first slot of the derivation that runs now.
    d0: u32,
    /// True while a derivation runs. Then the counts do not change and no other derivation starts.
    pub deriving: bool,
}

impl DTables {
    /// Clears the tables. The counts stay.
    pub fn clear(&mut self) {
        self.hot.truncate(0);
        self.rules.truncate(0);
        self.nodes.truncate(0);
        self.branches.truncate(0);
        self.slots.truncate(0);
        self.again.truncate(0);
        self.cur = None;
        self.maybe = false;
        self.path = 0;
        self.pred.truncate(0);
        self.frame.truncate(0);
        self.top = 0;
        self.next = 0;
        self.d0 = 0;
        self.deriving = false;
    }
}

/// The index of the table of the hot definitions for the constant `c` with the levels `ls`.
fn hot_index(c: u32, ls: u32) -> usize {
    let h = c.wrapping_mul(0x9E37_79B1) ^ ls.wrapping_mul(0x85EB_CA6B);
    (h >> (32 - D_HOT_BITS)) as usize
}

impl<S: Source<B>, B: Base> Checker<S, B> {
    /// The fire of the derived rule of the definition at the head of `w`, or `VId::NONE`. The count of the definition goes up, and a hot definition gets its rule here.
    pub(crate) fn v_rule(&mut self, w: VId) -> VId {
        let (c, ls, sp) = match self.vs.a.node(w) {
            VNode::Neu(VHead::Const(c, ls), sp) => (c, ls, sp),
            _ => return VId::NONE,
        };
        if self.vs.d.hot.is_empty() {
            let mut k = 0;
            while k < 1 << D_HOT_BITS {
                self.vs.d.hot.push(DHot::default());
                k += 1;
            }
        }
        let key = c.0.wrapping_add(1);
        let i = hot_index(key, ls.0);
        let e = self.vs.d.hot[i];
        if e.c != key || e.ls != ls.0 {
            if !self.vs.d.deriving {
                self.vs.d.hot[i] = DHot {
                    c: key,
                    ls: ls.0,
                    count: 1,
                    rule: 0,
                };
            }
            return VId::NONE;
        }
        let mut rule = e.rule;
        if rule == 0 {
            if self.vs.d.deriving {
                return VId::NONE;
            }
            let n = e.count + 1;
            self.vs.d.hot[i].count = n;
            if n < D_HOT {
                return VId::NONE;
            }
            rule = self.v_derive(c, ls, D_FAIL);
            let e2 = self.vs.d.hot[i];
            if e2.c == key && e2.ls == ls.0 {
                self.vs.d.hot[i].rule = rule;
            }
        }
        if rule < 2 {
            return VId::NONE;
        }
        self.v_fire(rule - 2, sp)
    }

    /// True if `c` is a `Nat` operation that the literal extension computes. Engine V does not derive a rule for it.
    fn v_nat_backed(&self, c: NameId) -> bool {
        c == self.b.nat_succ || self.nat_op_name_index(c) < self.b.nat_op_names.len()
    }

    /// True if `v` is an open `Nat` operation that the literal extension computes. A derivation keeps it folded, so a rule leaves the arithmetic to the extension.
    pub(crate) fn v_nat_folded(&self, v: VId) -> bool {
        if !self.vs.d.deriving || !self.vs.a.is_open(v) {
            return false;
        }
        match self.vs.a.node(v) {
            VNode::Neu(VHead::Const(c, _), sp) => {
                self.vs.a.spine_len(sp) == 2
                    && self.nat_op_name_index(c) < self.b.nat_op_names.len()
            }
            _ => false,
        }
    }

    /// A new slot, at the end of the slots of the derivation.
    fn v_slot(&mut self) -> VId {
        let p = self.vs.d.slots.len() as u32;
        let depth = self.vs.d.d0 + p;
        if p + 1 > self.vs.d.path {
            self.vs.d.path = p + 1;
        }
        let ty = self.vs.a.hole();
        let local = self.vs.a.local(depth, ty);
        self.vs.d.slots.push(DSlot {
            local,
            head: VId::NONE,
            k: 0,
            n: 0,
            np: 0,
        });
        local
    }

    /// Derives the rule of the definition `c` with the levels `ls`. The result is the value of the `rule` field of the table of the hot definitions. If `again` is not `D_FAIL`, the derivation looks for `Again` nodes, and the result replaces the rule `again` only if it has an `Again` node.
    fn v_derive(&mut self, c: NameId, ls: LevelListId, again: u32) -> u32 {
        if (again == D_FAIL && self.vs.d.rules.len() >= D_MAX_RULES)
            || self.vs.d.next >= D_MAX_SLOTS
            || self.v_nat_backed(c)
            || self.vs.bad
        {
            return 1;
        }
        let body = self.v_delta_body(c, ls);
        if body == VId::NONE || self.vs.bad {
            return 1;
        }
        let end = self.vs.work_end;
        let cap = self.vs.stats.work() + D_BUDGET;
        if cap < end {
            self.vs.work_end = cap;
        }
        let depth = self.vs.depth;
        let rdepth = self.vs.rdepth;
        let sn = self.vs.stk.len();
        let n0 = self.vs.d.nodes.len();
        let b0 = self.vs.d.branches.len();
        let a0 = self.vs.d.again.len();
        self.vs.d.path = 0;
        self.vs.d.deriving = true;
        self.vs.d.cur = if again == D_FAIL { None } else { Some((c, ls)) };
        self.vs.d.maybe = false;
        self.vs.d.slots.truncate(0);
        // The second derivation makes its slots with the depths of the first derivation, so its steps get the values of the first derivation from the memo.
        let d0 = if again == D_FAIL {
            D_DEPTH + self.vs.d.next
        } else {
            self.vs.d.rules[again as usize].d0
        };
        self.vs.d.d0 = d0;
        let mut f = body;
        let mut arity = 0;
        while arity < D_MAX_ARITY && !self.vs.bad && matches!(self.vs.a.node(f), VNode::Lam(..)) {
            let s = self.v_slot();
            f = self.v_apply(f, s);
            arity += 1;
        }
        let shaped = arity > 0 && !self.vs.bad && !matches!(self.vs.a.node(f), VNode::Lam(..));
        let mut root = D_FAIL;
        if shaped {
            root = self.v_explore(body, arity, 0, n0);
        }
        self.vs.d.deriving = false;
        self.vs.d.cur = None;
        self.vs.d.slots.truncate(0);
        // The depths of a derivation that fails stay used, because values with its slots stay in the memo.
        let dend = d0 - D_DEPTH + self.vs.d.path;
        if self.vs.d.next < dend {
            self.vs.d.next = dend;
        }
        let hit = self.vs.work_end != end && self.vs.stats.work() > self.vs.work_end;
        self.vs.work_end = end;
        if self.vs.bad {
            self.vs.d.nodes.truncate(n0);
            self.vs.d.branches.truncate(b0);
            self.vs.d.again.truncate(a0);
            if !hit {
                // A stop at the bound of the check: the check stops, and a later check can derive the rule.
                return 0;
            }
            self.vs.bad = false;
            self.vs.depth = depth;
            self.vs.rdepth = rdepth;
            self.vs.stk.truncate(sn);
            root = D_FAIL;
        }
        let empty = root != D_FAIL && matches!(self.vs.d.nodes[root as usize], DNode::NoLeaf);
        // The second derivation keeps the old rule if it finds no `Again` node, or if its frame is larger than the frame of the old rule, because a later rule can use the depths after the old frame.
        let same = again != D_FAIL
            && (self.vs.d.again.len() == a0
                || self.vs.d.path > self.vs.d.rules[again as usize].nframe);
        if root == D_FAIL || empty || same {
            self.vs.d.nodes.truncate(n0);
            self.vs.d.branches.truncate(b0);
            self.vs.d.again.truncate(a0);
            return 1;
        }
        let rule = DRule {
            c,
            ls,
            arity,
            d0,
            nframe: self.vs.d.path,
            root,
            fires: 0,
            again: again != D_FAIL || !self.vs.d.maybe,
        };
        if again != D_FAIL {
            self.vs.d.rules[again as usize] = rule;
            return again + 2;
        }
        self.vs.stats.rules += 1;
        self.vs.d.rules.push(rule);
        self.vs.d.rules.len() as u32 + 1
    }

    /// Pushes a node and gives its index.
    fn v_dnode(&mut self, n: DNode) -> u32 {
        self.vs.d.nodes.push(n);
        self.vs.d.nodes.len() as u32 - 1
    }

    /// The value of the slot at the index `i`: the local, or the constructor application if the slot is split.
    fn v_resolve(&mut self, i: u32) -> VId {
        let s = self.vs.d.slots[i as usize];
        if s.head == VId::NONE {
            return s.local;
        }
        let b = self.vs.stk.len();
        let mut j = 0;
        while j < s.n && !self.vs.bad {
            let x = self.v_resolve(s.k + j);
            self.vs.stk.push(x);
            j += 1;
        }
        let r = if self.vs.bad {
            VId::NONE
        } else {
            self.v_apply_stk(s.head, b, s.n as usize)
        };
        self.vs.stk.truncate(b);
        r
    }

    /// The node of the rule for `f` applied to the slots, with `depth` splits above it. `base` is the index of the first node of the rule.
    fn v_explore(&mut self, f: VId, arity: u32, depth: u32, base: usize) -> u32 {
        if self.vs.d.nodes.len() - base >= D_MAX_NODES {
            return D_FAIL;
        }
        let b = self.vs.stk.len();
        let mut i = 0;
        while i < arity && !self.vs.bad {
            let x = self.v_resolve(i);
            self.vs.stk.push(x);
            i += 1;
        }
        let app = if self.vs.bad {
            VId::NONE
        } else {
            self.v_apply_stk(f, b, arity as usize)
        };
        self.vs.stk.truncate(b);
        if self.vs.bad {
            return D_FAIL;
        }
        let r = self.v_whnf(app);
        if self.vs.bad {
            return D_FAIL;
        }
        let blk = if depth < D_MAX_SPLITS {
            self.v_blocker(r)
        } else {
            None
        };
        if self.vs.bad {
            return D_FAIL;
        }
        if depth > 0 && self.vs.d.cur.is_none() && !self.vs.d.maybe {
            // An `Again` node needs a call on the fields of a split, and the weak head normal form of that call waits on a field. So only a rule with a node that waits on a field gets the second derivation.
            let w = if depth < D_MAX_SPLITS {
                blk
            } else {
                self.v_blocker(r)
            };
            if self.vs.bad {
                return D_FAIL;
            }
            if let Some((p, _, _)) = w
                && p >= arity
            {
                self.vs.d.maybe = true;
            }
        }
        if depth > 0 {
            let a = self.v_again(r, arity);
            if self.vs.bad {
                return D_FAIL;
            }
            if a != D_FAIL {
                return self.v_dnode(DNode::Again(a));
            }
        }
        let leaf = if self.v_tsize(r, 0) <= D_TEMPLATE {
            DNode::Leaf(r)
        } else {
            DNode::NoLeaf
        };
        let (s, rslot, rls) = match blk {
            Some(x) => x,
            None => return self.v_dnode(leaf),
        };
        let rs = match self.rec_shape(rslot) {
            Some(x) => x,
            None => return self.v_dnode(leaf),
        };
        let induct = self.major_induct(rslot, rs.major_idx);
        let islot = self.env.find(induct);
        if islot == 0 {
            return self.v_dnode(leaf);
        }
        let nl = self.env.at(islot).lparams.len();
        let ctors = match &self.env.at(islot).kind {
            ConstKind::Induct(info) => info.ctors.clone(),
            _ => return self.v_dnode(leaf),
        };
        let mut items: Vec<rulean_store::LevelId> = Vec::new();
        let mut k = 0;
        let src = self.st.level_list_items(rls);
        let skip = if src.len() == nl + 1 { 1 } else { 0 };
        let fits = src.len() == nl || src.len() == nl + 1;
        while k + skip < src.len() {
            items.push(src[k + skip]);
            k += 1;
        }
        if !fits || ctors.len() > D_MAX_CTORS {
            return self.v_dnode(leaf);
        }
        let cls = self.st.level_list(&items);
        self.v_split(f, arity, depth, base, s, &ctors, cls, leaf)
    }

    /// The split node of `v_explore` on the slot `s` with the constructors `ctors` and their levels `cls`. A constructor with no shape gives the leaf.
    #[allow(clippy::too_many_arguments)]
    fn v_split(
        &mut self,
        f: VId,
        arity: u32,
        depth: u32,
        base: usize,
        s: u32,
        ctors: &[NameId],
        cls: LevelListId,
        leaf: DNode,
    ) -> u32 {
        let mut bs: Vec<DBranch> = Vec::new();
        let mut i = 0;
        let mut failed = false;
        let mut no_shape = false;
        while i < ctors.len() && !failed && !no_shape {
            let c = ctors[i];
            match self.ctor_shape(c) {
                Some((_, np, nf)) => {
                    let n = np + nf;
                    self.vs.d.slots[s as usize].np = np;
                    let k = self.vs.d.slots.len() as u32;
                    let mut j = 0;
                    while j < n {
                        self.v_slot();
                        j += 1;
                    }
                    let head = self.vs.a.mk_neu(VHead::Const(c, cls), VSpine::NIL, &[]);
                    self.vs.d.slots[s as usize].head = head;
                    self.vs.d.slots[s as usize].k = k;
                    self.vs.d.slots[s as usize].n = n;
                    let node = self.v_explore(f, arity, depth + 1, base);
                    self.vs.d.slots[s as usize].head = VId::NONE;
                    self.vs.d.slots.truncate(k as usize);
                    if node == D_FAIL {
                        failed = true;
                    }
                    bs.push(DBranch {
                        ctor: c,
                        ls: cls,
                        nargs: n,
                        p0: k,
                        node,
                    });
                }
                None => no_shape = true,
            }
            i += 1;
        }
        if failed {
            return D_FAIL;
        }
        if no_shape {
            return self.v_dnode(leaf);
        }
        let start = self.vs.d.branches.len() as u32;
        let mut j = 0;
        while j < bs.len() {
            self.vs.d.branches.push(bs[j]);
            j += 1;
        }
        self.v_dnode(DNode::Split(s, start, bs.len() as u32))
    }

    /// The first entry in `again` of the arguments of a call of the rule whose weak head normal form is the leaf `r`, or `D_FAIL`. Each argument of the call is the slot of the rule if the slot is not split, and a field of its constructor if the slot is split. At least one slot is split, so the call is on a part of each split argument, and a loop of these calls stops.
    fn v_again(&mut self, r: VId, arity: u32) -> u32 {
        let (c, ls) = match self.vs.d.cur {
            Some(x) => x,
            None => return D_FAIL,
        };
        let mut combos = 1;
        let mut split = false;
        let mut i = 0;
        while i < arity && combos <= D_MAX_AGAIN {
            let sl = self.vs.d.slots[i as usize];
            if sl.head != VId::NONE {
                split = true;
                combos *= sl.n - sl.np;
            }
            i += 1;
        }
        if !split || combos == 0 || combos > D_MAX_AGAIN {
            return D_FAIL;
        }
        let mut out = D_FAIL;
        let mut m = 0;
        let mut pick: Vec<u32> = Vec::new();
        while m < combos && out == D_FAIL && !self.vs.bad {
            pick.truncate(0);
            let mut rest = m;
            let mut j = 0;
            while j < arity {
                let sl = self.vs.d.slots[j as usize];
                if sl.head == VId::NONE {
                    pick.push(j);
                } else {
                    let nf = sl.n - sl.np;
                    pick.push(sl.k + sl.np + rest % nf);
                    rest /= nf;
                }
                j += 1;
            }
            let b = self.vs.stk.len();
            let mut j = 0;
            while j < pick.len() && !self.vs.bad {
                let x = self.v_resolve(pick[j]);
                self.vs.stk.push(x);
                j += 1;
            }
            let call = if self.vs.bad {
                VId::NONE
            } else {
                self.vs
                    .a
                    .mk_neu(VHead::Const(c, ls), VSpine::NIL, &self.vs.stk[b..])
            };
            self.vs.stk.truncate(b);
            if call != VId::NONE {
                let w = self.v_whnf(call);
                if !self.vs.bad && w == r {
                    out = self.vs.d.again.len() as u32;
                    let mut j = 0;
                    while j < pick.len() {
                        self.vs.d.again.push(pick[j]);
                        j += 1;
                    }
                }
            }
            m += 1;
        }
        out
    }

    /// The index of the slot of depth `d`, or `D_FAIL`.
    fn v_slot_pos(&self, d: u32) -> u32 {
        let i = d.wrapping_sub(self.vs.d.d0);
        if (i as usize) < self.vs.d.slots.len() {
            i
        } else {
            D_FAIL
        }
    }

    /// The slot that is not split and that a recursor in `r` waits on, with the slot of the recursor and its levels.
    fn v_blocker(&mut self, r: VId) -> Option<(u32, u32, LevelListId)> {
        let mut r = r;
        let mut i = 0;
        let mut out = None;
        let mut going = true;
        while going && i < D_BLOCKER && !self.vs.bad {
            i += 1;
            match self.vs.a.node(r) {
                VNode::Neu(VHead::Const(c, ls), sp) => {
                    let es = self.env.find(c);
                    let shape = if es == 0 { None } else { self.rec_shape(es) };
                    match shape {
                        Some(rs) if rs.major_idx < self.vs.a.spine_len(sp) => {
                            let a = self.vs.a.spine_arg(sp, rs.major_idx);
                            let m = self.v_whnf(a);
                            let node = if self.vs.bad {
                                VNode::Hole
                            } else {
                                self.vs.a.node(m)
                            };
                            match node {
                                VNode::Hole => going = false,
                                VNode::Neu(VHead::Local(d, _, val), msp)
                                    if val == VId::NONE && msp == VSpine::NIL =>
                                {
                                    let p = self.v_slot_pos(d);
                                    if p != D_FAIL && self.vs.d.slots[p as usize].head == VId::NONE
                                    {
                                        out = Some((p, es, ls));
                                    }
                                    going = false;
                                }
                                _ => r = m,
                            }
                        }
                        _ => going = false,
                    }
                }
                VNode::Neu(VHead::Proj(_, _, s), _) => r = self.v_whnf(s),
                _ => going = false,
            }
        }
        if self.vs.bad { None } else { out }
    }

    /// The number of open values of `v` plus `n`, up to just above `D_TEMPLATE`.
    fn v_tsize(&self, v: VId, n: u32) -> u32 {
        if n > D_TEMPLATE || v == VId::NONE || !self.vs.a.is_open(v) {
            return n;
        }
        let mut m = n + 1;
        match self.vs.a.node(v) {
            VNode::Neu(h, sp) => {
                if let VHead::Proj(_, _, s) = h {
                    m = self.v_tsize(s, m);
                }
                if let VHead::Local(d, _, _) = h
                    && d >= D_DEPTH
                    && self.v_slot_pos(d) == D_FAIL
                {
                    // A slot that is not on the path has no binding in a fire, so the template is not a leaf.
                    return D_TEMPLATE + 1;
                }
                let len = self.vs.a.spine_len(sp);
                let mut i = 0;
                while i < len && m <= D_TEMPLATE {
                    m = self.v_tsize(self.vs.a.spine_arg(sp, i), m);
                    i += 1;
                }
            }
            VNode::Pi(d, c) | VNode::Lam(d, c) => {
                m = self.v_tsize(d, m);
                m = self.v_tsize_env(c.env, m);
            }
            VNode::Susp(_, env, _) => m = self.v_tsize_env(env, m),
            _ => {}
        }
        m
    }

    /// `v_tsize` on each entry of `env`.
    fn v_tsize_env(&self, env: VEnv, n: u32) -> u32 {
        if !self.vs.a.env_is_open(env) {
            return n;
        }
        let len = self.vs.a.env_len(env);
        let mut m = n;
        let mut i = 0;
        while i < len && m <= D_TEMPLATE {
            m = self.v_tsize(self.vs.a.env_get(env, i), m);
            i += 1;
        }
        m
    }

    /// The fire of the rule `r` on the arguments of the spine `sp`, or `VId::NONE`.
    fn v_fire(&mut self, r: u32, sp: VSpine) -> VId {
        let mut rule = self.vs.d.rules[r as usize];
        let n = self.vs.a.spine_len(sp);
        if n < rule.arity || self.vs.bad {
            return VId::NONE;
        }
        if !rule.again && !self.vs.d.deriving {
            if rule.fires + 1 < D_AGAIN_HOT {
                self.vs.d.rules[r as usize].fires = rule.fires + 1;
            } else {
                // A hot rule: derive it again with the `Again` nodes. A rule with no `Again` node stays, and the test does not run again.
                self.vs.d.rules[r as usize].again = true;
                if self.v_derive(rule.c, rule.ls, r) == 0 || self.vs.bad {
                    return VId::NONE;
                }
                rule = self.vs.d.rules[r as usize];
            }
        }
        let base = self.vs.d.top;
        let end = base + rule.nframe;
        while self.vs.d.frame.len() < end as usize {
            self.vs.d.frame.push(VId::NONE);
        }
        self.vs.d.top = end;
        let fr = DFire {
            base,
            d0: rule.d0,
            n: rule.nframe,
        };
        let mut i = 0;
        while i < rule.arity {
            self.vs.d.frame[(base + i) as usize] = self.vs.a.spine_arg(sp, i);
            i += 1;
        }
        let mut node = rule.root;
        let mut out = VId::NONE;
        let mut going = true;
        let mut loops = 0;
        while going && !self.vs.bad {
            match self.vs.d.nodes[node as usize] {
                DNode::NoLeaf => going = false,
                DNode::Leaf(t) => {
                    let v = self.v_subst(fr, t);
                    out = self.v_apply_rest(v, sp, rule.arity);
                    going = false;
                }
                DNode::Split(p, start, len) => {
                    let x = self.vs.d.frame[(base + p) as usize];
                    let w = self.v_whnf(x);
                    let nx = self.v_guard(base, w, start, len);
                    if nx == D_FAIL {
                        going = false;
                    } else {
                        node = nx;
                    }
                }
                DNode::Again(a) => {
                    if self.v_again_bind(base, rule, a) {
                        // Each call again counts as a fire and an unfold, so the bound of the check stops a long loop.
                        loops += 1;
                        self.vs.stats.fires += 1;
                        self.vs.stats.unfolds += 1;
                        node = rule.root;
                        going = !self.v_spent();
                    } else {
                        going = false;
                    }
                }
            }
        }
        if out == VId::NONE && loops > 0 && !self.vs.bad {
            // A later call stopped on a test: the result is that call. Its weak head normal form is the leaf of the call before it, so it is equal to the first call.
            let b = self.vs.stk.len();
            let mut i = 0;
            while i < rule.arity {
                let x = self.vs.d.frame[(base + i) as usize];
                self.vs.stk.push(x);
                i += 1;
            }
            let v = self.vs.a.mk_neu(
                VHead::Const(rule.c, rule.ls),
                VSpine::NIL,
                &self.vs.stk[b..],
            );
            self.vs.stk.truncate(b);
            out = self.v_apply_rest(v, sp, rule.arity);
        }
        self.vs.d.top = base;
        if self.vs.bad || out == VId::NONE {
            return VId::NONE;
        }
        // A fire counts as an unfold in the work count, so the bound of the check stays. It uses no fuel: the fuel bounds the unfolds of a unary recursion, and a fire does one step of a recursion that the arena bound also limits.
        self.vs.stats.fires += 1;
        self.vs.stats.unfolds += 1;
        out
    }

    /// Binds the arguments of the call of the `Again` node at `a` to the slots of `rule`, in place of the bindings in the frame at `base`. Each argument is a slot on the path to the node, so it has a binding.
    fn v_again_bind(&mut self, base: u32, rule: DRule, a: u32) -> bool {
        let b = self.vs.stk.len();
        let mut i = 0;
        while i < rule.arity {
            let p = self.vs.d.again[(a + i) as usize];
            let x = self.vs.d.frame[(base + p) as usize];
            self.vs.stk.push(x);
            i += 1;
        }
        let mut i = 0;
        while i < rule.arity {
            self.vs.d.frame[(base + i) as usize] = self.vs.stk[b + i as usize];
            i += 1;
        }
        self.vs.stk.truncate(b);
        true
    }

    /// `v` applied to the arguments of `sp` from the index `from`.
    fn v_apply_rest(&mut self, v: VId, sp: VSpine, from: u32) -> VId {
        let n = self.vs.a.spine_len(sp);
        if from >= n || self.vs.bad {
            return v;
        }
        let b = self.vs.stk.len();
        self.vs.a.spine_push_args(sp, &mut self.vs.stk);
        let r = self.v_apply_stk(v, b + from as usize, (n - from) as usize);
        self.vs.stk.truncate(b);
        r
    }

    /// The branch of the split at `start` with `len` branches that matches the value `w` in weak head normal form, with the arguments of `w` bound to the slots of the branch. `D_FAIL` if no branch matches.
    fn v_guard(&mut self, base: u32, w: VId, start: u32, len: u32) -> u32 {
        if self.vs.bad || w == VId::NONE {
            return D_FAIL;
        }
        let w = self.v_str_whnf(w);
        if self.vs.bad {
            return D_FAIL;
        }
        if let VNode::Neu(VHead::Const(c, ls), sp) = self.vs.a.node(w)
            && (c != self.b.nat_zero || sp != VSpine::NIL)
        {
            return self.v_guard_ctor(base, c, ls, sp, start, len);
        }
        match self.v_nat_of(w) {
            Some(x) => self.v_guard_nat(base, x, start, len),
            None => D_FAIL,
        }
    }

    /// `v_guard` on the `Nat` literal `x`: zero takes the branch of `Nat.zero`, and another literal takes the branch of `Nat.succ` with the literal less one bound to the field, as the iota rule of engine V on a literal. A small literal less one is kept in `pred`.
    fn v_guard_nat(&mut self, base: u32, x: NRef, start: u32, len: u32) -> u32 {
        if !self.pin_on(PIN_NAT) {
            return D_FAIL;
        }
        let zero = Nat::zero();
        let is_zero = self.v_nat_ref(x, &zero).is_zero();
        let want = if is_zero {
            self.b.nat_zero
        } else {
            self.b.nat_succ
        };
        let bi = self.v_branch(start, len, want);
        if bi == D_FAIL {
            return D_FAIL;
        }
        let br = self.vs.d.branches[bi as usize];
        if is_zero {
            return if br.nargs == 0 { br.node } else { D_FAIL };
        }
        if br.nargs != 1 {
            return D_FAIL;
        }
        let n = match self.v_nat_ref(x, &zero) {
            Nat::Small(n) if *n <= D_PRED => *n,
            _ => 0,
        };
        if n > 0 && self.vs.d.pred.is_empty() {
            let mut k = 0;
            while k < D_PRED {
                self.vs.d.pred.push(VId::NONE);
                k += 1;
            }
        }
        let mut pv = if n > 0 {
            self.vs.d.pred[(n - 1) as usize]
        } else {
            VId::NONE
        };
        if pv == VId::NONE {
            let p = self.v_nat_ref(x, &zero).sub(&Nat::from_u64(1));
            pv = self.v_nat_lit(p);
            if n > 0 {
                self.vs.d.pred[(n - 1) as usize] = pv;
            }
        }
        self.vs.d.frame[(base + br.p0) as usize] = pv;
        br.node
    }

    /// `v_guard` on an application of the constant `c` with the levels `ls` and the spine `sp`: the branch of `c`, with the arguments bound to its slots.
    fn v_guard_ctor(
        &mut self,
        base: u32,
        c: NameId,
        ls: LevelListId,
        sp: VSpine,
        start: u32,
        len: u32,
    ) -> u32 {
        let bi = self.v_branch(start, len, c);
        if bi == D_FAIL {
            return D_FAIL;
        }
        let br = self.vs.d.branches[bi as usize];
        if br.ls != ls || self.vs.a.spine_len(sp) != br.nargs {
            return D_FAIL;
        }
        let mut j = 0;
        while j < br.nargs {
            let x = self.vs.a.spine_arg(sp, j);
            self.vs.d.frame[(base + br.p0 + j) as usize] = x;
            j += 1;
        }
        br.node
    }

    /// The index of the branch for the constructor `c` among the `len` branches at `start`, or `D_FAIL`.
    fn v_branch(&self, start: u32, len: u32, c: NameId) -> u32 {
        let mut i = start;
        let mut r = D_FAIL;
        while i < start + len && r == D_FAIL {
            if self.vs.d.branches[i as usize].ctor == c {
                r = i;
            }
            i += 1;
        }
        r
    }

    /// The value bound to the slot of depth `d` in the frame of the fire `f`, or `VId::NONE` if the slot is not a slot of its rule. The depth of a slot is `d0` plus its position. A template has only the slots of the path to its leaf, and the fire binds them before it reads the leaf.
    fn v_bound(&self, f: DFire, d: u32) -> VId {
        let i = d.wrapping_sub(f.d0);
        if i >= f.n {
            return VId::NONE;
        }
        self.vs.d.frame[(f.base + i) as usize]
    }

    /// The template `v` with the bound values of the fire `f` in place of the slots.
    fn v_subst(&mut self, f: DFire, v: VId) -> VId {
        if self.vs.bad || v == VId::NONE || !self.vs.a.is_open(v) {
            return v;
        }
        match self.vs.a.node(v) {
            VNode::Neu(h, sp) => self.v_subst_neu(f, v, h, sp),
            VNode::Pi(d, c) => {
                let d1 = self.v_subst(f, d);
                let e1 = self.v_subst_env(f, c.env);
                if self.vs.bad || (d1 == d && e1 == c.env) {
                    return v;
                }
                let c1 = VClo { env: e1, ..c };
                self.vs.a.mk(VNode::Pi(d1, c1))
            }
            VNode::Lam(d, c) => {
                let d1 = self.v_subst(f, d);
                let e1 = self.v_subst_env(f, c.env);
                if self.vs.bad || (d1 == d && e1 == c.env) {
                    return v;
                }
                let c1 = VClo { env: e1, ..c };
                self.vs.a.mk(VNode::Lam(d1, c1))
            }
            VNode::Susp(e, env, sub) => {
                let e1 = self.v_subst_env(f, env);
                if self.vs.bad || e1 == env {
                    return v;
                }
                self.vs.a.mk(VNode::Susp(e, e1, sub))
            }
            _ => v,
        }
    }

    /// `v_subst` on the neutral value `v` with the head `h` and the spine `sp`.
    fn v_subst_neu(&mut self, f: DFire, v: VId, h: VHead, sp: VSpine) -> VId {
        let b = self.vs.stk.len();
        let n = self.vs.a.spine_push_args(sp, &mut self.vs.stk);
        let mut same = true;
        let mut i = 0;
        while i < n && !self.vs.bad {
            let x = self.vs.stk[b + i];
            let y = self.v_subst(f, x);
            if y != x {
                same = false;
                self.vs.stk[b + i] = y;
            }
            i += 1;
        }
        let r = if self.vs.bad {
            VId::NONE
        } else {
            match h {
                VHead::Local(d, _, _) => {
                    let x = self.v_bound(f, d);
                    if x != VId::NONE {
                        self.v_apply_stk(x, b, n)
                    } else if same {
                        v
                    } else {
                        self.vs.a.mk_neu(h, VSpine::NIL, &self.vs.stk[b..b + n])
                    }
                }
                VHead::Proj(nm, k, s) => {
                    let s1 = self.v_subst(f, s);
                    if s1 == s && same {
                        v
                    } else {
                        let h1 = VHead::Proj(nm, k, s1);
                        self.vs.a.mk_neu(h1, VSpine::NIL, &self.vs.stk[b..b + n])
                    }
                }
                VHead::Const(..) => {
                    if same {
                        v
                    } else {
                        self.vs.a.mk_neu(h, VSpine::NIL, &self.vs.stk[b..b + n])
                    }
                }
            }
        };
        self.vs.stk.truncate(b);
        r
    }

    /// `v_subst` on each entry of `env`.
    fn v_subst_env(&mut self, f: DFire, env: VEnv) -> VEnv {
        if self.vs.bad || !self.vs.a.env_is_open(env) {
            return env;
        }
        let len = self.vs.a.env_len(env);
        let b = self.vs.stk.len();
        let mut i = 0;
        while i < len {
            let x = self.vs.a.env_get(env, i);
            self.vs.stk.push(x);
            i += 1;
        }
        let mut same = true;
        let mut j = 0;
        while j < len as usize && !self.vs.bad {
            let x = self.vs.stk[b + j];
            let y = self.v_subst(f, x);
            if y != x {
                same = false;
                self.vs.stk[b + j] = y;
            }
            j += 1;
        }
        let r = if same || self.vs.bad {
            env
        } else {
            self.vs.a.env_of(&self.vs.stk[b..b + len as usize])
        };
        self.vs.stk.truncate(b);
        r
    }
}
