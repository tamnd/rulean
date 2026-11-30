# 17. The codes of the kinds in a handle

This section gives the cause of the third failure of the Mathlib corpus run, and the change to the expression handle that removes it. The failure blocks M9 item 3 (the verdicts of the corpus).

## 17.1 The failure

After the change of section 16, the corpus run of the CLI on Mathlib (run 46277296628, branch of PR #292) still stops with "the store is full or the memory is above the limit of `--max-memory`". The memory object of the report gives these values in MiB:

| Run | Accepted | Checker | Exprs | Tables | Scratch | full_need | Budget | Resident |
|---|---|---|---|---|---|---|---|---|
| `rulean check` | 129902 of 721845 | 10013 | 3138 | 5008 | 1350 | 0 | 12786 | 8813 |
| `rulean olean` | 394057 of 789036 | 7638 | 2695 | 4344 | 171 | 0 | 12786 | 9169 |

The measure is 2773 MiB below the budget, and `full_need` is 0. So the memory budget did not stop the run.

## 17.2 Cause

An `ExprId` has 1 bit for the tier, 4 bits for the kind and 27 bits for the index (spec 04.2.1). So a tier has at most 2^27 = 134 M nodes of one kind. `push_node` gives no handle at this limit, and the store becomes full. The estimate of `full_need` is 0, because the growth of a frozen array has an estimate of 0 after section 16.

The store is full, but the measure is below the budget, and the arrays of names, strings and levels are far below their limit of 2^32. So the cause is the index limit of one kind of expression. With its side record, an `App` node uses 16 bytes, so 2^27 `App` nodes use 2048 MiB of the 3138 MiB of `Exprs`. Applications are the most frequent kind of node in Lean terms, so the frozen `App` array is the array at the limit. The report of the next run gives the number of frozen nodes of each kind (`frozen_nodes` in the memory object) to confirm this.

The two runs stop at the same declarations as in section 16, so the cause of the two failures is the same. In section 16, the estimate of the next growth of the full array went above the budget before the push reached the index limit. Spec 04.2.1 said that 2^27 nodes of one kind are sufficient for Mathlib. This is not correct for the frozen tier of the full export.

## 17.3 Change

The code field has 16 values, and the store uses only 10 of them. Now the 6 free codes are more blocks of `App`:

| Code | Kind | Index |
|---|---|---|
| 0 to 9 | the kind with this number (`BVar` 0, `Sort` 1, `Const` 2, `App` 3, `Lam` 4, `Pi` 5, `Let` 6, `Lit` 7, `Proj` 8, `FVar` 9) | the index field |
| 10 to 15 | `App` | the index field plus (code - 9) times 2^27 |

So a tier has at most 7 times 2^27 = 939 M `App` nodes, and 2^27 nodes of each other kind. The `rulean check` run of 17.1 has less than 3138 - 2048 = 1090 MiB of nodes that are not `App` nodes. A node uses at least 12 bytes with its side record, so each other kind has less than 95 M nodes, which is less than 71% of its limit.

A node with an index below 2^27 has the same handle as before the change. So the handles of a store with less than 2^27 nodes of each kind do not change, and the order of the handles does not change.

- `ExprId::new` gives the code of the kind if the index is below 2^27, and the code `9 + index / 2^27` if not.
- `ExprId::kind` gives the kind for the codes 0 to 9 and `App` for the codes 10 to 15. Before the change, the codes above 9 read as `FVar`, so the cost is the same.
- `ExprId::index` adds the block offset for the codes 10 to 15.
- `Store::node` and `Store::side` use a `match` on the code. The arm of a code from 0 to 9 reads the array of the kind with the index field and no other step.
- `push_node` uses the limit of the kind (`max_index`).

The handle stays 32 bits. The `wide` build is the other way to remove the limit, but it uses 27% more memory on Init (spec 04.2.1), and the memory of the Mathlib run is already above target P1.f.

## 17.4 Other layouts

Two other layouts were measured on the perf set of the Arena tests (the minimum of 3 runs of each export). The set has less than 2^27 nodes of each kind, so each layout does the same work, and only the code of the decode changes.

| Layout | Instructions | Change |
|---|---|---|
| before the change | 106.41 G | |
| codes 12 to 15 for `App`, 8 and 9 for `Lam`, 10 and 11 for `Pi`, the mask computed with shifts | 112.5 G (1 run, against 107.7 G for the binary before the change in the same session) | +4.5% |
| the same codes, the kind and the mask from tables of 16 entries | 109.55 G | +2.9% |
| the blocks of `App` of 17.3, `kind` and `index` with `#[inline(always)]` | 110.24 G | +3.6% |
| the blocks of `App` of 17.3 | 107.54 G | +1.1% |

The layouts with more codes for `Lam` and `Pi` change the code of most kinds, so the `match` on the kind needs a table or a second step. The layout of 17.3 keeps the codes 0 to 9. The sums of the same binary differ by up to 1.3 G between two sessions of measurement, so the cost of the layout of 17.3 is near the noise.

## 17.5 Result

The frozen `App` array has room for 7 times 2^27 nodes, so the full Mathlib export does not reach the limit. The `.rlb` format keeps its expression indices and does not change.

## 17.6 The load of the frozen table

After the change of 17.3, the corpus run 46286321836 (branch of PR #294) accepts 384701 of 721845 declarations with `rulean check`, and 606118 of 789036 with `rulean olean`. Then it stops again with a full store. The memory object gives `full_need` 4096 MiB, and a measure of 11922 MiB of a budget of 12786 MiB. The frozen tier has 268.4 M nodes, of which 229.9 M are `App` nodes. So the cause is not the limit of a kind. The frozen table has 2^29 slots of 8 bytes, and it doubles when its load goes above 1/2, which is at 2^28 nodes. The doubling needs 4096 MiB more, and this goes above the budget.

The change has two parts.

- A table has a dense mode, where it doubles at a load above 3/4 in place of 1/2. The store puts the frozen table in this mode when the next node makes the table double and the doubling goes above the budget. So 2^29 slots hold up to 402 M nodes. A walk is then longer. With linear probes, a walk for a new node reads about 8.5 slots at a load of 3/4, and about 2.5 slots at a load of 1/2. Since spec perf/20.5.2, the frozen expression table is always wide and doubles at a load above 3/4, so in the dense mode it doubles at a load above 7/8.
- In the dense mode, each new frozen node counts its own bytes against the budget. Before the change, only the growth of the table made a test of the budget in the frozen tier, because the measure counts the lengths of the frozen arrays (section 16). In the dense mode the table does not grow at 1/2, so without this test the arrays could go above the budget.

A run that stays below the budget does not use the dense mode, so its walks and its count of instructions do not change. The perf set of the Arena gives 107.8 G with the change, and 107.6 G before it (the minimum of 3 runs).

The report also gives 1 rejected declaration in both runs, with the verdict `resource`. A fault after the store is full can come from a wrong handle, so it is not a reject. Now a run with a full store gives 0 rejected declarations.
