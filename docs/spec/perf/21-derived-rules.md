# 21. The derived rules of engine V

This section gives the derived rules of engine V. A derived rule replaces the unfold of a hot definition with one step that goes from the arguments to the weak head normal form of the call. The design comes from nano-lean, which has the same rules (spec perf/09 and perf/18.4).

## 21.1 Why

Spec perf/19.16.3 shows the cost of one step of a long computation in engine V. Each unfold of a definition evaluates its body again: the matcher, the alternatives of the matcher and the minor premises of the recursor. On `magma-list-deep-n21`, 52% of the evals are such lambda terms, and each one prunes its environment and hash-conses a closure. The body of the definition is the same at each call. Only the arguments change.

A derived rule does the work of the body once. Engine V computes the weak head normal form of the body for each constructor form of the arguments that a recursor waits on, and it keeps the result as a template. A later call tests the constructor of its arguments, finds the template, and puts the arguments in it.

## 21.2 The derivation

Engine V counts the unfolds of each definition in the delta step of `v_whnf`. At the count `D_HOT`, engine V derives the rule of the definition. The count is kept for each constant and its levels, in a table of 4096 entries.

The derivation does these steps:

1. Engine V gets the value of the body of the definition. It peels the lambdas at the head of the value, up to `D_MAX_ARITY`, and it applies the value to one new local for each lambda. These locals are the slots of the rule. A slot has a depth above each depth of a check, and its type is a hole.
2. Engine V computes the weak head normal form of the application. Then it looks for the slot that a recursor waits on: the head is a recursor whose major premise has the weak head normal form of a slot that is not split. The search also goes through a projection, for at most `D_BLOCKER` steps.
3. If no recursor waits on a slot, the result is a leaf. If a recursor waits on a slot, engine V splits the slot. For each constructor of the inductive type of the recursor, the slot becomes the constructor applied to new slots for its parameters and its fields, and engine V goes back to step 2.
4. A leaf keeps the weak head normal form as its template. A template with more than `D_TEMPLATE` open values is not kept, and a fire that gets to it gives no result.

The result is a tree. Each inner node tests the constructor of one slot, and each leaf is a template.

| Limit | Value | Reason |
|---|---|---|
| `D_HOT` | 32 | a definition with fewer unfolds does not pay for its derivation |
| `D_MAX_RULES` | 4096 | the rules of one arena, one for each entry of the table of the hot definitions (21.7) |
| `D_BUDGET` | 2^16 | the work count of one derivation |
| `D_MAX_ARITY` | 16 | the arguments of a rule |
| `D_MAX_SPLITS` | 3 | the depth of the tree |
| `D_MAX_CTORS` | 8 | the constructors of one split |
| `D_MAX_NODES` | 64 | the nodes of one rule |
| `D_TEMPLATE` | 256 | the open values of one template |
| `D_BLOCKER` | 8 | the steps of the search for the slot |

A derivation that stops at its work bound fails, and the definition gets no rule. The state of the check comes back as it was before the derivation. A memo entry is written only when no stop happened before it, so the memos stay valid. A derivation that stops at the bound of the check makes the check stop, and a later check can derive the rule.

## 21.3 The fire

The delta step of `v_whnf` tries the rule of the head before the unfold. The fire does these steps:

1. It binds the first arguments of the call to the slots of the root.
2. At a split, it computes the weak head normal form of the bound value and finds the branch of its constructor. The branch must have the same levels and the same number of arguments. The arguments then bind to the slots of the branch. A `Nat` literal takes the branch of `Nat.zero`, or the branch of `Nat.succ` with the literal less one, as the iota rule of engine V. A string literal takes the branch of its constructor form.
3. At a leaf, it puts the bound values in place of the slots of the template, and it applies the result to the arguments that are left.

If no branch matches, the fire gives no result, and engine V unfolds the definition as before. A fire counts as one unfold in the work count of the check. It uses no fuel, because the arena bound also limits a long recursion.

A rule fires only in the delta step of `v_whnf`. The lazy delta of the equality does not use the rules, so the order of its unfolds does not change. The result of a fire does not go into the unfold memo.

## 21.4 Soundness

Reduction commutes with substitution. If the body of `f` applied to the slots `x` reduces to `t`, then `f a` reduces to `t[a/x]` for each list of arguments `a`. A split adds the condition that the weak head normal form of the tested argument is the constructor `c` applied to `b`. Then `f a` is definitionally equal to `f a'`, where `a'` has `c b` in place of that argument, and the leaf of the branch of `c` applies. So the result of a fire is a reduct of the call, and engine V gives no new equality.

A slot has no type. A rule that needs the type of an open value is not used while a derivation runs:

- The K rule does not apply to an open major premise.
- The eta rule of a structure does not apply to an open major premise.
- A `Nat` operation on an open value stays folded, and the literal extension computes it after the fire.

Each of these choices gives a template with fewer steps done. A template with fewer steps is still a reduct, so the choices do not change soundness.

The values of a derivation have slots in them, and no check value has a slot. So a memo entry of a derivation does not answer a query of a check. The arena reset clears the rules, because the templates are values of the arena.

Engine V still never rejects (spec perf/19.11). A derived rule changes how engine V reaches a weak head normal form, not the verdict rules.

## 21.5 The measures

The table gives the instructions of one thread on macOS against main with #329. The perf set is the least of 3 runs for each test.

| Input | Before | After | Change |
|---|---|---|---|
| perf set | 106.85 G | 104.89 G | 1.96 G less |
| `init` | 48.36 G | 46.45 G | 4.0% less |
| `std` | 88.26 G | 86.12 G | 2.4% less |

On the perf set, `grind-ring-5` goes from 5.79 G to 3.15 G, and `short-circuit-and-bad` goes from 22.80 G to 22.59 G. No other test changes by more than 0.1 G, except `gf3-matrix-product`. That test has a spread of 17.3 G to 19.3 G from run to run in both builds, and engine V does about 26000 evals on it, so the rules do not cause the spread. No exit code changes.

With `--confirm all`, engine V gives 0 disagreements on the Arena tests, `init` and `std`. Engine V declines fewer checks: 28 in place of 31 on `init`, and 80 in place of 94 on `std`. On `init`, engine V derives 512 rules, and they fire 140473 times. On `std`, it derives 1024 rules, and they fire 266790 times. The report gives these two counts as `rules` and `fires` in the object `engine_v`.

## 21.6 The compare with no unfold

The magma tests do not get faster with the rules alone. Engine V declines their main declaration at `vinfer.rs` in the compare of the type of an argument with the domain. The compare is `Eq _ a b =?= Eq _ c d`, and `Eq` has no definition. So the compare of the arguments before an unfold (`v_try_struct`) is the last rule, but it has the bound `TRY_WORK`, and its false is final.

A variant gives no bound to the compare when no side can unfold. With this variant, `magma-list-deep-n36` goes from 27.37 G to 7.97 G, and engine V accepts it. But `magma-list-pair-n21` goes from 10.06 G to 27.77 G. Engine V then computes the closed `decide` of the test itself, at about 136 k instructions for each case, against about 50 k for engine G. It runs out of fuel and declines, and engine G then does the full computation again. The perf set is about the same with the variant, so the variant is not merged.

The variant waits for a lower cost of each eval of engine V (design 1 of spec perf/19.16.5). When an eval of engine V costs less than a step of engine G, engine V can do the closed computations, and the variant gives the gain on `magma-list-deep-n36` with no loss on `magma-list-pair-n21`.

## 21.7 The number of rules

The first limit of the rules of one arena was 256. The counts of the report show that this limit stops the rules on the large inputs. On `init`, engine V derives 512 rules in 2 arenas, and on `std` it derives 1024 rules in 4 arenas. So each arena gets to the limit, and each hot definition after the limit has no rule for the remainder of the arena.

The limit also makes the measures of a change unstable. When the arena of a check resets at a different declaration, a different set of 256 definitions gets the rules. A change that makes fewer values can thus change the cost of `std` by 0.4% with no change in the rules themselves. A test of a change to the derivation showed this: two builds that derive the same rules with the same depths gave 83.88 G and 84.24 G on `std`.

The new limit is 4096. It is the number of entries of the table of the hot definitions (`D_HOT_BITS` is 12), and a definition must have an entry in that table before it gets a rule. So the table of the rules is never full before the table of the hot definitions.

| Input | Before | After | Change |
|---|---|---|---|
| `init` | 46.36 G | 45.51 G | 1.8% less |
| `std` | 83.81 G | 82.18 G | 1.9% less |

The table gives the instructions of one thread on server3 against main at #359. The counts are the same from run to run. On `init`, engine V now derives 1112 rules, and they fire 262600 times in place of 187661. On `std`, it derives 3057 rules, and they fire 557376 times in place of 442788. The evals go down by 7% on `init` and by 8% on `std`.

The perf set does not change. `magma-list-pair-n7`, `magma-list-pair-n21`, `magma-list-deep-n36`, `grind-field-kernel-cancel` and `gf3-matrix-product` change by less than 0.01%. The count of `short-circuit-and-bad` changes by 0.4 M from run to run with the same build, and the two builds give the same spread. No exit code changes.

The peak memory of one thread does not change on `init` (927 MiB before and after). On `std` it goes up by 11%, from 1169 MiB to 1299 MiB, because the rules and the values of their fires stay in the arena until the session resets. This is in the budget of `--max-memory`, because the arena of engine V counts in that budget (spec perf/19.10).

Engine V declines more checks with the new limit: 26 in place of 19 on `init`, and 48 in place of 29 on `std`. Engine F checks these declarations, so the verdicts do not change, and the counts above include the work of engine F. The report gives no stop at the work bound of a check (`fuel_stops` is 0 with both limits), and fewer stops at the bound of `v_try_struct` (22 in place of 31 on `init`, 127 in place of 196 on `std`). So the new declines come from a different cause.

A measure build prints the first stop of each declined check. On `init`, all the declines with both limits are small `_proof_` lemmas of `Init.Data.String.Decode` and `Init.Data.SInt.Lemmas`, which `omega` makes. The limit of 256 declines 17 of them, and the limit of 4096 declines 9 more of the same group. Each check stops at the nesting bound `V_RED_DEPTH` or at the bound of `v_try_struct`. At the nesting bound, engine V evaluates `Lean.Omega.LinearCombo.eval` and gets to `Int.subNatNat`, and then to `Nat.sub` of a local and a literal. The `Nat` extension does not apply to a local, so engine V unfolds `Nat.sub` through its `brecOn`, and each unit of the literal nests one `Nat.rec`. Engine R checks the same declarations with 16 iota steps of `Nat.rec`, because its compare finds the two sides equal before it needs this weak head normal form.

These declines cost little. Engine V stops after 2 k to 20 k of work, and engine F then checks a small lemma. A lazier compare of engine V for these lemmas is a later step.

## 21.8 The self-call rules

On `magma-list-deep-n36`, the declaration does 1296 cases, and each case does 4 lookups `l[i]!` in a list of 1296 entries. A lookup is a fire of the rule of `List.get!Internal`, and each step of the walk is a call of the same definition on the tail of the list and the index less one. So the test does about 3.36 M steps. Before this change, each step went through the `brecOn` structure of the compiled recursion: one fire of `List.get!Internal`, a projection of the `below` tuple and a fire of `List.get!Internal._f`. rpylean does the same steps at about 400 instructions for each step. Engine V used about 2300.

A self-call rule removes the `brecOn` structure from the step. The derivation tests each node below a split. It makes the calls of the rule on the parts of the split arguments: each split slot gives one of its constructor fields, and each slot that is not split stays. It tries at most 8 calls. If the weak head normal form of a call is the same value as the leaf of the node, the node becomes an `Again` node with the arguments of that call. The values are hash-consed, so the test is one compare of two value ids.

A fire that reaches an `Again` node binds the arguments of the call to the arguments of the rule and starts again at the root. Each step counts as a fire and an unfold, and the fire tests the bound of the check at each step. If a later step stops on a test, the result is the call of the definition on the arguments of that step.

The rule is sound for this reason. When the derivation accepts the call, the weak head normal form of the call is the leaf, and the leaf is a reduct of the first call. So the two calls are equal, and each step replaces a term with an equal term. A step is on the fields of a constructor, so the walk stops. Engine V still never rejects.

### 21.8.1 The depth of a slot

Each slot is a local of the arena. Before this change, each slot got a new depth, and a table of the rule gave the position of each depth in the frame of a fire. A read of a slot in a template went through that table, and this cost about 60 instructions for each fire on `magma-list-pair-n7`.

Now the depth of a slot is the first depth of its rule plus the position of the slot on its path: first the arguments, and then the fields of each split on the path. The branches of a split use the same depths, because they already used the same positions in the frame. A read of a slot is then one subtraction and one test of the bound of the frame.

This is sound for three reasons. The values are pure, so two branches that use the same local make no change to each other. A template has only the slots of its path, because the derivation does not make a leaf of a template with a local that is not on its path. The memo keys are the full values, so a value of one branch can come from the memo only for the same value in a different branch.

A fire keeps the values of its slots in a frame with one entry for each position on the longest path of its rule. A fire writes the arguments, each split writes the fields of its constructor, and a step writes only the new arguments. A fire reads only the positions on the path to its node, and it writes each of them before it reads it. So a frame needs no clear and no test on a read.

The depths of a derivation that fails stay used, because the memo keeps values with its locals.

### 21.8.2 The literal less one

A split on a `Nat` literal binds the literal less one to the field of `Nat.succ`. Engine V keeps the value of the literal `n` less one in an array of the tables of the rules for each `n` up to 4096. The arena reset clears the array.

### 21.8.3 The second derivation

The test of the calls costs a weak head normal form of each call, and most rules never use an `Again` node. So a first derivation does not look for `Again` nodes. A rule counts its fires, and at 128 fires engine V derives it again with the test. The new rule takes the place of the old rule only if it has an `Again` node. In both cases the rule does not do the test again.

The second derivation uses the depths of the first derivation, so its steps get the values of the first derivation from the memo. It keeps the old rule if its longest path is longer than the frame of the old rule, because a later rule can use the depths after the old frame.

An `Again` node needs a call on the fields of a split, and the weak head normal form of that call waits on a field. So the first derivation marks a rule when a node below a split waits on a field slot. A rule with no mark gets no second derivation. On `init`, 1 of the 202 rules with 128 fires has an `Again` node, and on `std`, 1 of 394.

### 21.8.4 The measures

The table gives the instructions of one thread on Linux (server3, `perf stat`) against main with the limit of 21.7.

| Input | Before | After | Change |
|---|---|---|---|
| `magma-list-deep-n36` | 7.855 G | 4.118 G | 47.6% less |
| `magma-list-deep-n21` | 0.695 G | 0.460 G | 33.8% less |
| `magma-list-pair-n7` | 2.205 G | 2.195 G | 0.4% less |
| `grind-field-kernel-cancel` | 5.965 G | 5.880 G | 1.4% less |
| `init` | 45.51 G | 45.47 G | 0.1% less |
| `std` | 82.18 G | 82.11 G | 0.1% less |

The tests `magma-list-pair-n21`, `gf3-matrix-product` and `short-circuit-and-bad` change by less than 0.1%. No exit code changes.

These steps were measured and are not merged:

- A frame with one entry for each slot of the rule. Each fire then clears all the entries, and rule 13 of `magma-list-deep-n36` has 13 slots. It gave 5.04 G on `magma-list-deep-n36`, and `std` was 1.5% slower.
- A frame with a stamp on each entry, so a fire does not clear the frame. The test of the stamp on each read and write cost more than the clear: 5.90 G on `magma-list-deep-n36`.
- A table of the position of each slot depth, with a new depth for each slot (the first form of this change). It cost about 60 instructions for each fire, and `magma-list-pair-n7` was 5.4 M slower than main.
- The literal less one in the memo of the literal value (a new memo slot of `VArena`). It made `memo` slower on each weak head normal form, and `std` was 0.8 G slower with no change of the counts of engine V.
- A table of 256 entries with a hash of the literal. The 1296 literals of a walk do not fit, so it gave no gain.
- The test of the calls in the first derivation of each rule. It cost 0.4 G on `std`, and the second derivation of 21.8.3 removes this cost.
- A second derivation at 512 or 1024 fires in place of 128. It lost a part of the gain on the deep tests and gave no gain on `std`.
- A second derivation only for the rules of the field mark, at 16 fires. It gave about the same count on `init` and 0.06 G more on `std`.
