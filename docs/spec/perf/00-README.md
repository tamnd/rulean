# Performance spec

This part of the spec sets the performance goal of rulean and the plan to reach it. It adds to spec 08 and does not replace it. Where the two disagree, this part has priority, because it is newer and it uses newer measurements.

## Goal

rulean must be at least 10 times faster than each popular Lean 4 kernel on the same input. Section 01 defines "popular", "faster" and the corpora. It also gives the targets as numbers.

## Files

| File | Content |
|---|---|
| 01-goal.md | the goal, the popular kernels, the measure, the targets |
| 02-research.md | the other kernels and the techniques that make them fast, with sources |
| 03-rulean-today.md | the measurements and the profiles of rulean in November 2026 |
| 04-architecture.md | the new design of the check, from first principles |
| 05-input.md | the new design of the read and the parse |
| 06-in-process.md | the new design of the kernel inside `lean` and `lake build` |
| 07-plan.md | the milestones, the work items, the gates and the releases |
| 08-where-time-goes.md | the measures of Init after the first M9 steps, and the work that follows |
| 09-rivals.md | what the fastest rivals do, and the changes to engine F that follow |
| 10-engine-g.md | engine G, the machine for closed terms, the step `ground_cmp`, the large numbers, and the next work |
| 11-engine-choice.md | a new profile of Init, and the rule that picks engine F or engine R for each declaration |
| 12-first-principles.md | the cost of a check from first principles, where rulean makes terms, and the design of shared values for engine F |
| 13-shared-store.md | one frozen store for the workers of the check stage, its gate and its measured result |
| 14-job-order.md | the order of the jobs of the check stage, the serial part of a run, and the overlap of the add stage and the check stage |
| 15-f-budget.md | the cause of the memory failure of Mathlib with the default engine, and the budget for the engine R steps of engine F |
| 16-memory-measure.md | the cause of the second memory failure of Mathlib, and the measure of the frozen tier by the lengths of its arrays |
| 17-handle-codes.md | the cause of the third failure of Mathlib, and the 6 free codes of the kind field of a handle as more blocks of `App` |
| 18-rival-bench.md | a benchmark of rulean and 7 other kernels on the same machine, the local targets, and the gap to the goal |
| 19-engine-v.md | engine V, which checks with shared values, pruned environments and memos in the values, its gates, the order of the work, the measures of the long computations and the peel of the value check |
| 20-export-memory.md | the cause of the fourth memory failure of Mathlib, the cost of each export node, and the theorem tier that releases the values of theorems |
| 21-derived-rules.md | the derived rules of engine V, which replace the unfold of a hot definition with a tree of constructor tests and templates |

## Rules for this part

1. Each number has a source. A number that we measured has the command, the machine and the date. A number from another project has a URL.
2. A guess is marked [U]. A guess is not a reason to merge a change. A measurement is.
3. Speed never changes a verdict. Each change keeps the soundness rules of spec 05.1 and the parity rules of spec 11.
4. The core crates stay in the Aeneas subset (spec 10.6). A technique that needs code outside the subset goes into a crate outside the core, or it is not used.

## Copies

This part has two copies with the same text: `docs/spec/perf/` in the repository and `2148l/perf/` in the notes. A change to one copy is also a change to the other copy.
