# 18. A benchmark of rulean and the rivals

This section gives a benchmark of rulean and 7 other kernels on the same machine, with the same inputs and one thread. It answers one question: is rulean 10 times faster than the popular kernels (section 01)? The answer is no. Section 19 gives the change of the architecture that follows.

## 18.1 Method

- Machine: Apple M4, 10 cores, 24 GB, macOS 15.8.4. Other jobs ran on the machine, so the wall times are not good. The instruction counts are good (12.6).
- Date: 30 November 2026.
- Measure: the instructions retired that `/usr/bin/time -l` gives, for one run of each kernel on each input, with one thread. Section 03 shows that a local count is near the count of the Arena. For example, nanoda on Init is 237.4 G here and 223.8 G on the Arena.
- rulean: main at ff9f711 (v0.8.15 and #281), `rulean check --threads 1 --report /dev/null`, built with `cargo build --release`.
- Rivals: each rival is built from the revision that the Arena uses, with `cargo build --release --locked` and `RUSTFLAGS="-C target-cpu=native"`, and without PGO. gruszka reads a packed file, so its count is the sum of `susz pack` and of the check.
- Official: `leanchecker --from-export` of Lean v4.35.0.
- Inputs: the 44 perf tests of the Arena, and the exports `init-prelude`, `init` and `std` of the large set.
- A verdict is correct if a good test gives exit 0, and if a bad test gives an exit that is not 0, 2 (decline) or 142 (the time limit). nanoda stops with a panic (exit 101) on some bad tests, and the Arena counts this as a reject.

The script `scripts/rivals.sh` runs one export on a list of kernels and prints one line for each kernel.

| Kernel | Revision | Command |
|---|---|---|
| nanoda | 0da9f98 | `nanoda config.json` with `num_threads` 1, the export on standard input |
| sokonanoda | 9a021b6 | `sokonanoda --stdin --nat-extension --string-extension --axiom-allow-all --threads 1` |
| kefir | 095cff9 | `kefir --axiom-policy=allow-all-declared-axioms`, the export in the variable `IN` |
| con-ron | de06320 | `con-ron --verified --jobs=1` |
| nano-lean | 5cd4a25 | `nl-fast -q -j 1 --no-cache` |
| gruszka | edd7d47 | `susz pack --no-index`, then `gruszka FILE 1` |
| official | v4.35.0 | `leanchecker --from-export` |

## 18.2 Results

All counts are in G instructions. rulean-R is rulean with `--engine R`.

| Input | rulean | rulean-R | nanoda | official | sokonanoda | kefir | con-ron | nano-lean | gruszka |
|---|---|---|---|---|---|---|---|---|---|
| `init-prelude` | 0.59 | 0.58 | 0.98 | 2.46 | 0.32 | 0.82 | 1.11 | 0.23 | 0.29 |
| `init` | 81.02 | 80.89 | 237.36 | 413.00 | 26.73 | 110.36 | 155.13 | 25.43 | 25.09 |
| `std` | 144.26 | 143.07 | 364.47 | 682.19 | 44.78 | 193.86 | 243.12 | 41.85 | 40.75 |
| sum of the 44 perf tests | 199.0 | 328.9 | 1000.4 | 1485.7 | 211.9 | 194.4 | 757.9 | 100.9 | 163.4 |

rulean, nanoda and official give the correct verdict on each of the 44 perf tests. The ratios of rulean are these:

| Input | Against nanoda | Against official | Against nano-lean | Against gruszka |
|---|---|---|---|---|
| `init` | 2.9 times faster | 5.1 times faster | 3.2 times slower | 3.2 times slower |
| `std` | 2.5 times faster | 4.7 times faster | 3.4 times slower | 3.5 times slower |
| perf tests | 5.0 times faster | 7.5 times faster | 2.0 times slower | 1.2 times slower |

Thus rulean is not 10 times faster than nanoda or official on any input of this set.

## 18.3 The largest gaps on the perf tests

| Test | rulean | nanoda | nano-lean | gruszka |
|---|---|---|---|---|
| `good/app-lam` | 46.32 | 30.87 | 0.11 | 0.47 |
| `good/magma-list-deep-n36` | 27.60 | 228.35 | 2.88 | 57.28 |
| `good/magma-string-pair-n9` | 25.09 | 38.23 | 3.06 | 4.69 |
| `bad/short-circuit-and-bad` | 22.54 | 23.19 | 1.18 | 4.29 |
| `good/gf3-matrix-product` | 17.65 | 25.57 | 7.62 | 16.68 |
| `good/magma-list-pair-n21` | 10.13 | 92.17 | 14.53 | 19.91 |
| `good/beta-ladder` | 6.20 | 8.53 | 0.07 | 0.32 |
| `good/magma-string-n4` | 6.33 | 13.14 | 1.45 | 1.66 |
| `good/let-ladder` | 5.37 | 4.65 | 0.07 | 0.16 |
| `good/grind-ring-5` | 5.37 | 8.35 | 1.39 | 1.66 |

On `app-lam`, `beta-ladder` and `let-ladder`, rulean is slower than nanoda. These tests make a long chain of beta steps or `let` steps on one term. A checker with substitution makes a new term at each step, and a checker with values makes no term. kefir and sokonanoda also use values, and they use less than 0.3 G on these three tests.

## 18.4 Where the time of the rivals goes

`nl-fast` has options that turn off parts of nano-lean. Each line is one run on `init`.

| nano-lean run | Instructions | Change |
|---|---|---|
| default (values, session of 64 MiB, reorder) | 25.43 G | |
| `--import-only` | 2.56 G | the parse |
| `--no-reorder` | 26.57 G | +4% |
| `--session-mib 1` | 43.54 G | +71% |
| `--session-mib 4096` | 22.84 G | -10% |
| `--term-core` (substitution on terms) | 140.22 G | +451% |

The same runs of rulean on `init`:

| rulean run | Instructions |
|---|---|
| default | 80.87 G |
| `--parse-only` | 8.69 G |
| `--session off` | 145.39 G |

Three facts follow.

1. The term core of nano-lean uses 140.2 G on `init`, and its value core uses 25.4 G. The two cores have the same parse and the same session. So the method of the check (values, and no new terms) gives a factor of 5.5. Engine R of rulean uses 72 G after the parse, which is about half of the term core of nano-lean. Small steps on engine R cannot give a factor of 3.6 more (12.8 and 12.9).
2. A session across declarations is a large part of the gain in both checkers. nano-lean loses 71% with a session of 1 MiB, and rulean loses 80% with no session.
3. The parse of rulean uses 8.69 G, and the import of nano-lean uses 2.56 G. The target of 18.5 is 23.7 G for the full run, so the parse of today uses 37% of it.

## 18.5 The targets

The goal of section 01 is a count of at most one tenth of the count of each popular kernel. The counts of 18.2 give these local targets:

| Input | One tenth of nanoda | One tenth of official | rulean today |
|---|---|---|---|
| `init` | 23.7 G | 41.3 G | 81.0 G |
| `std` | 36.4 G | 68.2 G | 144.3 G |
| perf tests | 100.0 G | 148.6 G | 199.0 G |

The target on `init` is below the count of gruszka (25.1 G) and of nano-lean (25.4 G). So rulean must be faster than the fastest rival to reach the goal. The budget for `init` is at most 3 G for the parse and at most 20.7 G for the check.

## 18.6 Decision

The gap is a factor of 3.4 on `init`, and the cause is the method of the check, not one hot function. Section 19 gives a new engine, engine V, that checks with values from the start of a declaration to its end. The parse goes to at most 3 G in a later step (section 05).
