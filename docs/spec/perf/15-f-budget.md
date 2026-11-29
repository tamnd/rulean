# 15. A budget for the engine R steps of engine F

This section gives the cause of the failure of the Mathlib corpus run with the default engine, and the change that removes it. The failure blocks M9 item 5 (the Mathlib verdict) and M10 item 3 (the in-process kernel of PR #281).

## 15.1 The failure

The corpus run of the CLI with the default engine stopped on `CategoryTheory.Sheaf.H` with `MemoryLimit`. The calibration run of PR #281, which checks Mathlib in-process with the default engine, gave these heartbeats (rulean against the C++ kernel):

| Declaration | rulean | C++ |
|---|---|---|
| `CategoryTheory.Sheaf.H` | 54.4 M | 2.0 M |
| `CategoryTheory.Sheaf.cohomologyPresheafFunctor` | 54.4 M | 2.0 M |
| `CategoryTheory.Sheaf.H.equiv₀` | 56.0 M | 4.6 M |

In that run, 201 declarations had more heartbeats in rulean than in the C++ kernel. The rule of spec 09.6.4 is that rulean never has more.

## 15.2 Measurements

Machine: the local machine, load average 35 to 40 from other work, 2026-11-29. Input: `slice.rlb`, the closure of `CategoryTheory.Sheaf.H`, `intervalIntegral.intervalIntegrable_cpow` and `AlgebraicGeometry.Proj.awayι_comp_map` in the Mathlib export, written by `rulean pack --keep` in the corpus workflow (34774 declarations, 132 MB). Binary: main at PR #286.

Command: `rulean check --max-memory 8G --timeout 1500s --report rep.json slice.rlb`, with `--engine R` for the second row.

| Engine | Result | User time | Maximum RSS | `CategoryTheory.Sheaf.H` |
|---|---|---|---|---|
| default | `MemoryLimit` on `CategoryTheory.Sheaf.H` | 130.9 s | 5.49 GB | 126.3 s |
| R | accept | 87.3 s | 2.53 GB | 26.0 s |

The load of the machine makes the wall times long, so the user times are the better measure.

Command: `rulean explain slice.rlb CategoryTheory.Sheaf.H`, with `--engine R` for the second row. The trace counts the rules that engine R applies.

| Engine | Delta steps | Proof irrelevance steps | Engine F queries |
|---|---|---|---|
| default | 10,720,279 | 68,147 | 1 (equal, confirmed by engine R) |
| R | 245,733 | 1,536 | 0 |

## 15.3 Cause

The declaration has one query that engine R does not decide in its try of `R_BUDGET` heartbeats, so engine F gets the query. Engine F tries proof irrelevance at the steps of the comparison where one value can be a proof (`conv_proof_irrel`). The step reads both values back to terms and uses engine R for their types. The read back of an evaluated value is a large term, and the type of a large term costs many engine R steps. In this query, engine F did 68,147 such steps, and they used 10.7 M delta steps of engine R. The terms of the read back stay in the store, so the memory grows until the limit.

Engine F has no budget for this work. The arena has the cap `MAX_NODES`, but engine F releases a region when an array is more than half full, so the cap does not stop the query. Engine R counts a heartbeat at each step, also in a step of engine F, so the heartbeats of the declaration were far above the count of the C++ kernel.

## 15.4 Change

1. Engine F sets the limit `r_lim` for its query, as the try of engine R does (spec perf/11.23). The engine R steps of the query can use `F_BEATS` (2^20) heartbeats and `F_INTERNS` (2^22) interns of the store. At the limit, engine R stops with a fault, engine F stops, and engine R decides the query. The failures that the stopped steps cached are removed, as after the try. The other queries of the declaration use engine R only (`f_declined`).
2. A try that does not decide the query does not count its heartbeats. This is the try of engine R that used its budget, and engine F when it gives a fault or "not equal". Then the heartbeats of the query are the heartbeats of the engine R query that decides it. The work of a try is bounded by its budget, so the change does not remove a limit on the time.
3. The report gives the count `f_over` of the queries that stopped at the limit, and the count `r_over` of the tries of engine R that used their budget.

## 15.5 Result

Same machine, input and command as 15.2.

| Binary | Result | User time | Maximum RSS | `f_over` |
|---|---|---|---|---|
| main | `MemoryLimit` | 130.9 s | 5.49 GB | (no count) |
| this change | accept | 49.7 s | 4.57 GB | 1 |

`CategoryTheory.Sheaf.H` is not in the 10 slowest declarations of the run. The slowest is `AlgebraicGeometry.Proj.awayι_comp_map` with 11.3 s. The run used 38 queries of engine F, and 28 of them gave "equal".

The local checks of the change: 225 of 225 Arena tests give the expected verdict, the 28 exports of the corpus have no difference, and the perf sum is 105.9 G and 108.1 G instructions in two runs, against 107.9 G for main. This is in the noise, so the change does not change the perf sum.

The corpus run and the calibration run of Mathlib follow after the merge.
