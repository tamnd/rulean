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

## 20.5 Design

The design has three parts. Each part is a PR, and each PR gives the memory object of a corpus run.

1. **A theorem tier.** A first pass over the export marks each expression line that a line outside the value of one theorem refers to. The pass reads only the indices of the lines, so it does not make nodes. The parser then puts the unmarked nodes of the value of a theorem in a third tier, and the store clears this tier after the check of the theorem. A marked node goes in the frozen tier as now. So no node changes its tier, and no handle changes. The theorem keeps the byte range of the export lines between the previous declaration line and its own line. A per-node offset would cost 8 bytes for each node, so it is not used. The time of the first pass is in the report, and it must be less than 5% of the time of the check.
2. **The read again of a theorem value.** If lazy delta unfolds a theorem whose value was released, the checker parses the byte range of 1 again into the scratch tier, with a temporary index for the lines of the range. A line outside the range is a marked node, so it already has a frozen handle. The export file is mapped, so a read again costs only the lines of the range. The count of these reads goes in the report.
3. **No table for the export nodes.** If the measure of 20.4 shows that the parse finds almost no equal node in the frozen table, the parse appends a node without a walk of the table. The checker keeps one handle for each term in its own tier. A checker node that is equal to an export node then has a different handle. A missed share must cost time and not a verdict. [U: each test of equality by handle in engine R and engine F must be checked to have a structural test after it.] The perf set measures this cost, and part 3 is not merged if the perf set is slower.

## 20.6 Gate

- The Mathlib corpus run with one thread gives the verdict of official for each declaration, and the peak resident memory is at most 4096 MiB (P1.f).
- The perf set of the Arena is not slower than before part 1 (the minimum of 3 runs).
- 225 of 225 Arena tests give the expected verdict, and the 28 exports give 0 differences.
