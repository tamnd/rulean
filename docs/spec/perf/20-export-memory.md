# 20. The memory of the export terms

This section gives the cause of the fourth memory failure of the Mathlib corpus run, and the design that removes it. The failure blocks M9 item 3 (the verdicts of the corpus) and the target P1.f (at most 4096 MiB on Mathlib).

## 20.1 The failure

The corpus run 46307911484 (main after PR #295, one thread) stops with "the store is full or the memory is above the limit of `--max-memory`". The memory object of the report gives these values:

| Run | Accepted | Frozen nodes | Exprs | Tables | Scratch | Budget | Peak resident |
|---|---|---|---|---|---|---|---|
| `rulean check` | 384701 of 721845 | 268.4 M | 5175 MiB | 5268 MiB | 1428 MiB | 12786 MiB | 12824 MiB |
| `rulean olean` | 606118 of 789036 | 268.4 M | 5177 MiB | 5268 MiB | 1416 MiB | 12786 MiB | 10902 MiB |

Of the 268.4 M frozen nodes, 228.0 M are `App` nodes, 16.2 M are `Lam` nodes and 15.3 M are `Pi` nodes. Official uses 10134 MiB for the full export. Source: `check.json`, `olean.json` and `gate.txt` of the artifact `corpus-mathlib` of run 46307911484, on the GitHub runner of the corpus workflow, 2026-11-29.

## 20.2 Cause

The checker puts the nodes that it makes in the scratch tier, and it clears the scratch tier after each declaration (spec 04.8). The session copies some scratch nodes into the frozen tier at the end of each declaration, so that its entries stay valid (spec perf/11.16).

An earlier version of this section said that the session copies only 13.2 M nodes. That value came from the count `promoted` of the report, and the count did not include the copies with free variables. These copies are almost all copies. The corpus run 46362659897 (main at a506210) gave these values for the check of Mathlib: 107.0 M nodes from the parse, and a frozen growth of 160.5 M nodes for theorems, 28.5 M nodes for definitions and 7.2 M nodes for inductive types. So the session copies are the largest part of the frozen tier, and the nodes of the export are the second part.

PR #306 corrects the count and limits the copies to 25% of the nodes of the parse (option `--session-copies`). On Init this limit removes 2.0 M of 3.6 M copies, the peak memory goes from 732 MB to 461 MB, and the instructions do not change. The design of 20.5 is still necessary, because the nodes of the export alone are more than the budget of P1.f.

A frozen node costs about 40 bytes:

| Part | Bytes for each node | Source |
|---|---|---|
| the node and its side record (hash and info) | 20 | 5175 MiB for 268.4 M nodes |
| the slot of the frozen table at a load of 1/2 | 16 | 2^29 slots of 8 bytes |
| the slot of the index of the parser (export index to handle) | 4 | one `u32` for each expression line |

The frozen tier only grows, and the run stops at about half of the declarations. So the full export needs much more than the budget, and a change of the table load (17.6) or of the measure (16.3) cannot give 4096 MiB. A smaller node does not give 4096 MiB either: with all export nodes in memory, the budget allows less than 8 bytes for each node, and a handle alone is 4 bytes.

So the target needs fewer resident nodes, not smaller nodes.

## 20.3 Which nodes are necessary

A check of a declaration reads:

1. its own type and value;
2. the types of the constants that it refers to;
3. the values of the definitions that delta unfolds;
4. the values of the theorems that lazy delta unfolds. Engine R unfolds a theorem only when the two sides do not become equal before it, so this is rare. [U for Mathlib: the count of theorem unfolds is not measured.]

The value of a theorem is necessary only in its own check and in item 4. The export gives each distinct expression once, and a node of a theorem value can also be a part of a later type or value. So a node can be released after the check of a theorem only if no later declaration refers to it.

## 20.4 The measures before the change

The design depends on four values of the Mathlib export that are not measured. A new subcommand `rulean stats` reads an export with one pass and writes them. It does not check the declarations, so it is fast and its memory is the parser index.

| Value | Why |
|---|---|
| the count of expression lines | the size of the frozen tier with all nodes |
| the share of the nodes that only the value of one theorem reaches | the nodes that the release of 20.5 removes |
| the share of these nodes that a later declaration refers to | the nodes that the release must keep |
| the count of parse interns that find an equal node in the frozen table | the use of the table for the export nodes |

The corpus workflow runs `rulean stats` before the check, so the values come from the same export as the check.

The corpus run 46362659897 gave these values for Mathlib: 112.1 M lines, 107.0 M expression lines and 721845 declarations, of which 524582 are theorems. Only the value of one theorem reaches 63.8% of the expression lines. Of the lines that the value of a theorem reached first, a later declaration reached 12.7%. No line that a theorem value reaches comes before the previous declaration line. The parse found an equal node in the frozen table for 0% of the interns. The pass took 18.6 s, and the check took 946 s of CPU time.

## 20.5 Design

The design has two parts. Each part is a PR.

### 20.5.1 The theorem tier

Parts 1 and 2 of the first version of this design are one part, because the measures of 20.4 show that a third tier of the store is not necessary. The theorem tier uses the scratch tier, which the store already clears after each declaration.

1. **The first pass.** If the input is a regular NDJSON file and the check is sequential, `check` first reads the file with the pass of `rulean stats`. The pass keeps the line number of each expression line and, for each theorem, the index of its value, the byte offset and the line number of the line after the previous declaration line, and the byte offset of the theorem line. A theorem is lazy if each line that only its value reaches is in this range, and if only its value reaches the line of the value. The result is one bit for each line of the file: the line is reached only by the value of a lazy theorem.
2. **The parse.** The parse does not make a node for a marked line. It reads only the index of the line, and the index gets the handle `LAZY`. A reference to `LAZY` from a line that is not marked is a parse error, so a wrong mark cannot give a wrong term. The value of a lazy theorem is `LAZY`. The parser stays in memory after the parse, because its index tables are necessary for the second read.
3. **The check of a lazy theorem.** Before the check, the checker reads the byte range of the theorem from the file and parses its marked lines again, into the scratch tier. The other lines of the range already have a frozen node. The declaration then has the scratch value. The environment keeps `LAZY` as the value of the theorem. The store clears the scratch tier after the check, as for each declaration.
4. **The axioms.** The axioms of a theorem come from its value too (spec 09.4). The value is in the store only during the check, so the CLI computes the axioms of the value before the check and adds them to the set of the theorem after the check.
5. **An unfold of a lazy theorem.** The value of a theorem with the value `LAZY` is not available, so each engine sees the theorem as a constant with no value, and notes its name. If the check of a declaration fails and a name is noted, the CLI reads the values of the noted theorems into the frozen tier, puts them in the environment, and checks the declaration again. A theorem is read at most one time in this way. A check that notes a name and accepts the declaration keeps no session entry, because a `whnf` entry can then stop before the real normal form. So a lazy theorem can change the time of a check but not its verdict.
6. **The mode.** The option `--theorem-tier on|off|auto` selects the mode. The default `auto` uses the tier for a file of at least 1 GiB. A small export fits in memory without the tier, and the tier costs time (see the measures). The report has the object `theorem_tier`, with the skipped lines, the lazy theorems, the reads, the loads into the frozen tier, the checks again and the time of the first pass.
7. **The limit of the session copies.** The base of the limit of `--session-copies` is the count of the expression lines of the first pass, so the tier does not make the limit smaller.

The measures with `--theorem-tier on` (one thread, Apple M-series, the minimum is not taken):

| Export | Frozen nodes of the parse | Peak memory | Instructions | Lazy theorems | Loads |
|---|---|---|---|---|---|
| Init, tier off | 6.14 M | 411 MB | 81.3 G | | |
| Init, tier on | 1.66 M | 257 MB | 93.4 G | 35988 | 0 |
| Std, tier off | 9.93 M | 827 MB | 147.6 G | | |
| Std, tier on | 3.14 M | 593 MB | 166.7 G | 62216 | 0 |

The first pass costs about 10 G instructions on Init, which is more than the parse. On Mathlib the pass of `rulean stats` took 2% of the time of the check. [U: the peak memory of a corpus run of Mathlib with the tier.]

### 20.5.2 A smaller table for the export nodes

The first form of this part removed the frozen table for the export nodes. The parse appended each node with no walk of the table. That form is not safe. Spec perf/11.17 makes two equal terms without a binder the same node, so a compare by handle is the full compare for these terms, and two different handles give false. A local test of the first form on Init rejects `Bool` with `BadCtor`, because the constructor check compares the return type with the inductive application by handle. Thus the export nodes stay in the frozen table.

This part makes the table smaller in place of removing it. The memory report of the corpus run 46381736090 (Mathlib, theorem tier on) gives these parts of the checker:

| Part | Bytes |
|---|---|
| Tables | 3129 M |
| Expression nodes | 1884 M |
| Scratch tier | 1429 M |
| Names | 168 M |
| Others | 84 M |

The frozen tier has 72.9 M nodes at the end: 38.8 M from the parse and 34.1 M from the check. The parse reserves the table from the size of the file and the share of the lines that the tier keeps, which gives 2^27 slots. The table doubles when its load goes above 1/2, which is at 67.1 M nodes. So the check makes the table double to 2^28 slots of 8 bytes, 2048 MiB. During the doubling the old and the new slots are in memory together, 3072 MiB.

The change:

- A table has a wide mode, where it doubles at a load above 3/4 in place of 1/2. The frozen expression table always uses this mode, and it keeps the mode when it doubles. On Mathlib the 72.9 M nodes then stay in 2^27 slots, 1024 MiB, and the doubling does not occur.
- The dense mode of 17.6 adds to the wide mode. A wide table in the dense mode doubles at a load above 7/8.
- The store tests its budget when the load of the frozen table goes above 1/2, as before the change. This test is done one time for each size of the table, so a run below the budget does not measure its memory at each new node. Thus the nodes between the load of 1/2 and the load of 3/4 also count against the budget.

- The table keeps the largest count of values that it holds before it grows. The modes and each doubling set this limit, so the test at each new value is one compare. The first build of this change computed the load from the modes at each new value, and it added about 1% of instructions on Init and Std, also with no change of capacity.

With linear probes, a walk for a new node reads about 2.5 slots at a load of 1/2 and about 8.5 slots at a load of 3/4. On Init and Std the reserve gives the same capacity as before, and the load stays below 1/2, so the walks do not change. Std has 10.67 M frozen nodes in 2^25 slots, a load of 0.32.

| Run, one thread | Before | After |
|---|---|---|
| Init, instructions | 51.96 G, 52.05 G | 51.56 G, 51.77 G |
| Std, instructions | 94.30 G, 94.90 G | 93.48 G, 94.04 G |
| Perf set, 44 tests, lowest of 3 | 113.7 G | 113.3 G |

The peak memory of Init and Std does not change, because their tables do not reach the load of 1/2. The verdicts of the 225 Arena tests, of the vrun exports and of Init and Std do not change. [U: the peak memory of a corpus run of Mathlib with this change.]

## 20.6 Gate

- The Mathlib corpus run with one thread gives the verdict of official for each declaration, and the peak resident memory is at most 4096 MiB (P1.f).
- The perf set of the Arena is not slower than before 20.5.1 (the minimum of 3 runs).
- 225 of 225 Arena tests give the expected verdict, and the 28 exports give 0 differences.
