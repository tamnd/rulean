# 13. One frozen store for the workers

This section gives the design of M10 item 5. The workers of the check stage use one frozen store, and they do not copy it.

## 13.1 Measurements

Machine: the local Apple M-series machine, load average about 7 from other work, 2026-11-29. Command: `rulean check --threads T --report /dev/null init.ndjson`, with the binary of PR #280.

| Threads | Wall | Instructions | Max RSS |
|---|---|---|---|
| 1 | 11.9 s | 79.0 G | 947 MB |
| 4 | 6.5 s | 93.6 G | 2151 MB |
| 8 | 7.3 s | 101.5 G | 3606 MB |

A probe of `Store::memory` before the check stage gives these parts for Init: expressions 175.1 MB, tables 143.2 MB, names 10.5 MB, strings 1.2 MB, levels 0.1 MB and literals 0.01 MB. Thus the frozen expressions and their table are about 95% of the store.

A `sample` profile of the run with 4 threads shows that the copy of the store (`Nodes::clone`) has about 20 of the 2490 samples of each worker. So the copy costs less than 1% of the wall time on Init. The cost of the copies is the memory: each worker adds about 350 MB on Init, and on Std one thread uses 880 MB and four threads use 3285 MB (08.3.5). The store of Mathlib is about 25 times larger than the store of Init [U], so four copies do not fit in the memory of the Arena machine [U].

## 13.2 Design

- The store has a generic parameter `B: Base`. A base gives the frozen expressions of another store, and it cannot change them. `NoBase` is the default and has no expressions. So the store of one thread and the store of the FFI do not change.
- A worker store has the shared frozen store of the main checker as its base. A frozen handle with an index below the base length of its kind is a node of the base. A frozen node that the worker makes, for example a promotion of the session, gets the next index after the base length, and it goes to the arrays of the worker.
- The intern of a node first looks in the table of the base, and then in the table of the worker. So a node has one handle in a worker, as with the copy.
- The base length of `NoBase` is the constant 0. The compiler removes the extra test for a store with no base.
- The trait gives operations: read a node, read a side record, find a node in the frozen table, the counts, and a copy of the store with no expressions. It does not give a borrow of the base store, because the Aeneas subset does not let a borrow be inside an `Option` (rule S10).
- The implementation of `Base` for a shared reference is in the CLI, outside the Aeneas subset. The core sees only the generic parameter, as for `Source` (06.2.1).
- The names, the levels, the strings and the literals are still copied, because they are about 5% of the store.

## 13.3 Gate

- The verdicts and the reports do not change with the thread count (08.3.4).
- The max RSS with 4 threads on Init goes down by at least 600 MB.
- The instructions and the wall time with 1 thread do not go up by more than the noise of the perf sum (about 1%).

## 13.4 Result

Machine: the local machine, load average 18 to 20 from other work, 2026-11-29. `copy` is the binary of main with the copy of the store. `shared` is the binary of this section. The wall times are not reliable at this load, so the table gives the instructions and the user time.

| Threads | Binary | Instructions | User time | Max RSS |
|---|---|---|---|---|
| 1 | copy | 79.1 G to 79.4 G | 15.6 s | 920 MB |
| 1 | shared | 78.8 G to 78.9 G | 15.4 s to 15.8 s | 900 MB to 918 MB |
| 4 | copy | 93.8 G to 94.9 G | 18.0 s to 20.6 s | 1924 MB to 2090 MB |
| 4 | shared | 100.1 G to 100.8 G | 19.4 s to 21.0 s | 987 MB to 1020 MB |

- The reports have the same verdict, exit code, accepted and rejected counts, axioms, deviations and quarantine with 1, 2 and 4 threads, and with the copy and the shared store. The steps, the interns and the cache counts change a little from one run with 4 threads to the next with either binary, because the order of the jobs changes the caches of each worker.
- With 4 threads the max RSS goes down by about 1050 MB (51%). The gate asks for 600 MB.
- With 1 thread the instructions do not change, because one thread uses no worker store.
- With 4 threads the workers use about 6.5% more instructions. The interns and the steps are within 0.3% of the copy, so the work is the same, and each read of a frozen node costs more. A read of `node` or `side` loads the base length of the kind, compares the index with it, and selects the array of the base or of the worker. A profile shows no other new cost.

These are the changes that we measured and did not keep:

- `side` was not inlined after the change. `#[inline(always)]` on `side` takes the cost from 13% to 6.5%, and it is kept.
- A worker table that starts as a copy of the table of the base, so that one walk finds all frozen nodes, uses 400 MB more and does not use fewer instructions. Thus the second walk of the intern is not the cost.

A possible next step is a tier bit for the frozen nodes of a worker. Then the tier of the handle selects the array, as for the scratch tier, and a read has no extra compare. It takes one index bit from each kind, so we need a measurement of the largest kind count on Mathlib before the change. An estimate from Init: the Init export has 6.1 M expression nodes in 348 MB, so the Mathlib export of 5.9 GB has about 104 M nodes, and more than half of them are applications [U]. With one bit less, a kind has at most 2^26 (67 M) nodes, so the applications of Mathlib can be more than the limit without the `wide` feature [U].
