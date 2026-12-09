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

Engine V declines more checks with the new limit: 26 in place of 19 on `init`, and 48 in place of 29 on `std`. Engine F checks these declarations, so the verdicts do not change, and the counts above include the work of engine F. The report gives no stop at the work bound of a check (`fuel_stops` is 0 with both limits), and fewer stops at the bound of `v_try_struct` (22 in place of 31 on `init`, 127 in place of 196 on `std`). So the new declines come from a different cause, and to find it is the next step.

