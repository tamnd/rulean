# 16. The memory measure of the frozen tier

This section gives the cause of the second failure of the Mathlib corpus run, and the change to the memory measure that removes it. The failure blocks M9 item 3 (the verdicts of the corpus).

## 16.1 The failure

After the change of section 15, the corpus run of the CLI on Mathlib (run 46269666299, branch of PR #291) still stops with "the store is full or the memory is above the limit of `--max-memory`". The new memory object of the report (PR #290) gives these values in MiB:

| Run | Accepted | Checker | Exprs | Tables | Scratch | full_need | Budget | Resident |
|---|---|---|---|---|---|---|---|---|
| `rulean check` | 129902 of 721845 | 10355 | 3480 | 5008 | 1350 | 3072 | 12786 | 9085 |
| `rulean olean` | 394057 of 789036 | 7918 | 2975 | 4344 | 171 | 3072 | 12786 | 9169 |

The session counts are the same as in the run before PR #291, so the session copy is not the cause.

## 16.2 Cause

The value of `full_need` is 3072 MiB, which is 2^27 times 24 bytes. This is the estimate for the growth of the arrays of one kind of node at a capacity of 2^27: 8 bytes for the side record and at most 16 bytes for the node. A table growth has a power of two times 8 bytes, so 3072 MiB is not a table growth. So the frozen array of one kind (most probably `App`) was full, and the estimate of the next growth put the measure above the budget.

The measure counted the capacity of each array, and the estimate of a growth added the full current size again. For a large frozen array, both values are larger than the real memory:

1. A large array is a separate mapping of the allocator. The pages after the length are not written, so they are not in the resident memory.
2. A growth of a large array is a `realloc`. On Linux, glibc moves the mapping with `mremap`, and on macOS, the large allocator copies the pages with `vm_copy`. In the two cases, the new part is not in the resident memory until it is written.

So the measure was 10355 MiB plus 3072 MiB, but the resident memory was 9085 MiB.

## 16.3 Change

The frozen tier only grows. No call removes a frozen node, so each element of a frozen array before its length was written once, and no element after its length was written. The new measure of the frozen tier counts the length of each array, and the estimate of the growth of a frozen array is 0. The estimate of a table growth does not change, because a new table writes each of its slots.

The scratch tier does not change. Its arrays are used again after `clear`, so their pages stay in the resident memory, and the measure counts their capacities.

## 16.4 Result

Machine: the local machine, load average 16 to 23 from other work, 2026-11-29. Input: the std export of the Arena (101146 declarations, 584 MB).

| Binary | Measure with no budget | Resident | 950 MiB budget | 870 MiB budget |
|---|---|---|---|---|
| main at PR #290 | 912 MiB | 1032 MiB | full store | not run |
| this change | 827 MiB | 770 MiB | accept | accept |

The resident memory on macOS changes from run to run with the load of the machine, so the two resident values are not a comparison. The measure of this change is still above the resident memory of its run. The time does not change (17.1 s and 17.7 s of user time).

The corpus run on Mathlib with this change gives the verdict for M9 item 3.
