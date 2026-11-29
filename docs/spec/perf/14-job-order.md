# 14. The order of the jobs and the serial part of a run

This section gives the measurements for M10 item 6. The item said that the jobs of the check stage follow the dependency graph, so that a long declaration does not wait at the end of the job list. The measurements show that the end of the job list costs less than 1% on Init, and that the serial part of the run costs about one third of the wall time with 4 threads. So the item changes.

## 14.1 Measurements

Machine: the local machine (4 performance cores and 6 efficiency cores), load average 25 to 26 from other work, 2026-11-29. Binary: the binary of PR #282 with a probe that prints the start and the end of each job. The probe is not in the repository.

Command: `rulean check --threads 4 --report /dev/null init.ndjson`.

| Part | Value |
|---|---|
| Jobs | 251 |
| Sum of the job times | 62.6 s |
| Sum of the job times divided by 4 | 15.65 s |
| End of the check stage | 15.76 s |
| Longest job | 1.14 s (job 15, 14 declarations) |
| Correlation of the cost estimate and the job time | 0.45 |
| Add stage (`plan`) | 0.88 s |
| Wall time of the run | 23.6 s |
| User time of the run | 24.7 s |

With `--parse-only`, the parse of the 348 MB export uses 1.75 s of user time, about 200 MB/s on one thread.

- The check stage ends 0.11 s (0.7%) after the end of a perfect split of the job times. The order `largest_first` of the costs already gives a good split, though the cost estimate is not a good estimate of the time of one job.
- The load of the machine makes the wall times long, so the user times are the better measure. The parse and the add stage use about 2.7 s of user time, and the check stage uses about 22 s. On 4 free cores this gives about 2.7 s + 22 s / 4 = 8.2 s, and the serial part is about one third of it. With more threads the serial part is a larger part.

## 14.2 Result for item 6

An order of the jobs from the dependency graph can remove at most the 0.7% of 14.1 on Init. That is below the noise of the perf sum, so this step does not get an implementation.

## 14.3 The next step: the check stage overlaps the add stage

A job needs only the constants before its cut. So a job can start when the add stage is past the cut of its last declaration, and the check stage can run at the same time as the add stage and the parse. This is the dependency graph that matters for the wall time: it removes most of the 2.7 s of 14.1 from the critical path [U for the exact gain].

The problem is the store. A worker reads the frozen nodes of the main store through a shared borrow (13.2). While the add stage runs, the main store grows, so the main thread needs a mutable borrow at the same time. Safe Rust does not allow that with plain arrays, and the core crates have no unsafe code and no atomics. These are the possible designs:

- The main store keeps its nodes in chunks of fixed size, and a chunk does not move after it is full. The CLI publishes the number of full chunks with an atomic counter, and a worker reads only the published chunks. This needs a type outside the Aeneas subset for the chunks, as `Shared` is outside it.
- The add stage runs in parts. A part of the declarations is parsed and added, and then a new frozen copy of the new nodes goes to the workers. This needs no shared growth, but each part waits for the end of the parse of that part.

This is a new item of the work after M10 (07.2). It is not an item of M10.
