# Changelog

All changes that a user can see are in this file. The format follows Keep a Changelog, and the versions follow Semantic Versioning. Before 1.0, a minor version closes a milestone of `docs/spec/14-milestones.md` and a patch version is a step inside a milestone.

## [Unreleased]

## [0.11.3] - 2026-12-10

This release is a step of the milestone M14 (#354). The PGO build is now trained on `init` too, engine V keeps its session longer and has larger memos, and the parse reads the usual lines with less general code. On the PGO build with one thread, `init` now uses 38.71 G instructions and `std` uses 68.47 G, against 41.25 G and 74.69 G at v0.11.2. `--confirm all` gives 0 disagreements on `init`, `std` and the Arena tests.

### Changed

- `scripts/pgo-build.sh` makes the export of `init` with `leanexport` of the official Lean 4.36.0 release, checks its digest, and adds it to the training set on Linux. On the PGO build, `init` goes from 41.25 G to 40.67 G instructions and `std` goes from 74.68 G to 73.47 G (#365).
- The session limit of engine V is now one eighth of the memory budget of each checker, from 512 MiB to 2048 MiB, and the arena bound of one check is the growth from the start of the check. `init` and `std` have no session reset now (#368).
- The largest eval memo of engine V has 2^22 entries and the largest equality cache has 2^20 entries. `std` uses 1.35% fewer instructions (#369).
- The parse reads an `app` line with word compares and reads each number from one word. The `app` intern has a short path for a store with no base and no epochs. The parse of `init` goes from 8.74 G to 7.01 G instructions, and the checks of `init` and `std` use 4.05% and 3.59% fewer instructions (#370).
- The loop of the lines does not make the result of a line that the fast path read with no error, and `lam` and `forallE` lines get the short intern. The parse of `init` goes from 7.01 G to 6.59 G instructions, and the checks of `init` and `std` each use 1.07% fewer instructions (#372).

### Fixed

- The `wide` clippy job and the work gate of the `lake comparator` job pass again. The work baseline has the counts after the derived rules of M14 and the memo sizes of #369 (#366, #371).

### Documentation

- The spec sections perf/19.35 and 19.36 give the profile of `std` with the PGO build and the measures of the training sets (#365).
- The spec sections perf/19.37 and 19.38 give the session limit and the memo sizes of engine V (#368, #369).
- The spec sections perf/05.10 and 05.11 give the profile of the parse, the word read of the `app` line, the short intern paths and the measures (#370, #372).

## [0.11.2] - 2026-12-09

This release is a step of the milestone M14 (#354). Engine G now runs on open terms, engine V gives closed computations to engine G, the compare of two argument lists looks at the atoms first, and the derived rules of engine V can call themselves. On a build without PGO, `init` now uses 45.47 G instructions and `std` uses 82.11 G, against 45.48 G and 82.64 G at v0.11.0. `--confirm all` gives 0 disagreements on `init`, `std` and the Arena tests.

### Changed

- A schoolbook `Nat` product skips the zero limbs of the long operand when at most half of its limbs are not zero. Engine V gives a closed `Nat` operation to engine G before it computes the arguments, and it gives a closed compare with a `Bool` or `Nat` value to engine G when engine V does not compute the value with 2^20 work. On a build without PGO, `gf3-matrix-product` goes from 20.05 G to 4.18 G instructions, `magma-list-pair-n21` goes from 15.47 G to 10.83 G, and the sum of the perf tests goes from 76.96 G to 56.39 G (-26.7%). `init` and `std` go up by less than 0.5% (#358).
- Engine G now runs on terms with free variables. The machine is lazy, so a free variable that the computation does not read stays in its thunk, and a step that reads a free variable stops engine G. On a build without PGO, `short-circuit-and-bad` goes from 23.94 G to 4.28 G instructions, and the sum of the perf tests goes from 96.63 G to 76.96 G (-20.4%). `init` and `std` do not change (#357).
- Engines F and R compare the pairs of atoms of two argument lists first: a constant with no arguments, a literal or a sort. A false atom pair then stops the compare before a pair that needs a long computation. Engine R does not try structure eta on two applications of the same constructor with all their arguments. `refute-cheap-last` goes from 538 M to 12 M instructions. The mask table of engine V uses 0 as its free key, so the table comes from the allocator as zero pages and the first check of engine V does not fill it (#359).
- The limit of the derived rules of one arena of engine V is now 4096, the size of the table of the hot definitions. Before this change, the limit was 512, and the large arenas of `init` and `std` lost rules. `init` goes from 46.36 G to 45.51 G instructions and `std` goes from 83.81 G to 82.18 G (#361).
- A derived rule of engine V can now call itself. A walk on a list or on a `Nat` literal then loops in the rule and does not go through `brecOn`. `magma-list-deep-n36` goes from 7.86 G to 4.12 G instructions, `magma-list-deep-n21` goes from 0.70 G to 0.46 G, and `init` and `std` go down by less than 0.1% (#363).

### Security

- `serde_json` is now 1.0.157, and `serde` is now 1.0.230. This removes three advisories against `serde_json` and a yanked `serde_core` from the lock file. `serde_json` is used only by the tools, not by the kernel (#362).

### Documentation

- The spec section perf/19.32 gives the root cause of the cost of `short-circuit-and-bad`, the change to engine G and the measures.
- The spec section perf/19.33 gives the cost of the closed computations in engine V, the sparse product, why engine G is not always the faster engine, and the measures.
- The spec section perf/19.34 gives the cost of `refute-cheap-last`, the order of the argument compares, the start cost of engine V, and a `callgrind` profile of `magma-list-deep-n36` (#359).
- The spec sections perf/21.7 and 21.8 give the limit of the derived rules, the cause of the declines of engine V on `init` and `std`, the self-call rules, and the steps that were measured and not merged (#361, #363).

## [0.11.1] - 2026-12-02

This release is a step of the milestone M14 (#354). Engine V now compares again a pair that it could not compare in the bound of `v_try_struct`, so engine R does not check these declarations again. On a build without PGO, the sum of the perf tests goes from 127.72 G to 96.63 G instructions. `--confirm all` gives 0 disagreements on `init`, `std` and the Arena tests.

### Changed

- Engine V compares a pair again when its compare stopped on the bound of `v_try_struct` and no side of the pair can unfold. Before this change, engine V gave false for two equal values, as in a `decide` proof, and engine R checked the declaration again. The retry has a bound of its own. On a build without PGO, the sum of the perf tests goes down by 24.3%, and `init` and `std` go up by 1.4% and 0.9% (#355).

### Documentation

- Spec perf/19.31 compares engine V with the rivals test by test (#355).

## [0.11.0] - 2026-12-02

This release closes the milestone M13 (#344). M13 measured the cost of each step of engine V and tried to make this cost smaller. The step count of engine V is near the least count for its keys, so the gap to the goal of 01 is the cost of one step in the verified subset. On the Arena run, `init` is about 41.3 G instructions against the goal of 22.4 G. No step of M13 gave 1% or more with a correct verdict, so this release has no change to the code.

### Documentation

- Spec perf/19.22 and 19.23 give the check of a lambda and the profile after #342 (#345).
- Spec perf/19.24 gives the fixed-field layout of the term nodes (#346).
- Spec perf/19.25 gives two changes of the parse (#347).
- Spec perf/19.26 gives a mask of the loose bound variables in the store (#348).
- Spec perf/19.27 gives the parse with no frozen table (#349).
- Spec perf/19.28 gives a mask of the arguments that a definition uses (#350).
- Spec perf/19.29 gives the work of engine V that is not necessary (#351).
- Spec perf/19.30 gives the end of M13 (#352).

## [0.10.0] - 2026-12-01

This release closes the milestone M12 (#325). On the PGO build of the Arena entry, `init` uses about 37 G instructions, `std` about 68 G, and the perf set 90.58 G. Each Arena test gives the expected verdict, and `--confirm all` gives 0 disagreements on the Arena tests, `init` and `std`.

### Changed

- The Arena entry and the release binaries use profile-guided optimization (#338).
- The theorem prop test reads the sort of the engine V type check. Engine R does not infer the type of each theorem a second time. This gives about 1 G instructions less on `init` and on `std` (#340).
- The tables and the memos of engine V use a hash with one product for each step. The store hash of the terms does not change. This gives about 6% less on `init` and on `std` (#341).
- Engine V compares two binder bodies by their terms before it evaluates them. The work of engine V goes down by 5.9% on `init` and by 9.0% on `std` (#342).

### Documentation

- The profile workflow profiles the default engine order (#339).
- The spec has the new sections perf/19.19 (the profile after PGO), perf/19.20 (the root cause of the remaining gap) and perf/19.21 (the compare with no eval) (#341, #342).

## [0.9.1] - 2026-12-01

### Changed

- The frozen expression table takes a load of 3/4. This makes the table smaller with no loss of speed (#324).
- Engine V gives a lambda a constant codomain when the type of the body has no local. This removes the abstraction of the body type (#326).
- The mirror converts a constant only at its first lookup (#327).
- The lazy delta of engine V unfolds the side of a taken branch first (#329).
- Engine V derives a rule for a hot definition. The perf test `grind-ring-5` goes from 5.79 G to 3.15 G instructions (#332).
- The parse reads all whole lines of the read buffer in one call. The parse of `init` goes from 8.67 G to 7.50 G instructions (#334).
- The value check of engine V peels the lambdas of the value with the pi of the type. `init` goes from 48.69 G to 47.38 G instructions (#336).

### Fixed

- Engine V does not use a scratch handle again in its session after the store makes a new scratch generation. Before this fix, an old handle could point to a new term and engine V could stop with a crash (#328).

## [0.9.0] - 2026-11-30

### Changed

- Engine V is the first engine of the default check. It checks each declaration first. When engine V declines a declaration, engine F does the check of that declaration, so the verdicts do not change (#320).
- Engine V keeps the environments in frames and keeps a memo for the unfolds of definitions (#317).
- The memory budget counts the memory of engine V (#318).
- Each check of engine V has a work bound. When a check goes above the bound, engine V declines the declaration (#319).
- The work baseline of the release has the values of the new default engine. On Init, the work goes from 120126032 to 52085460. On Std, the work goes from 214033839 to 90730182 (#321).

### Documentation

- The spec has the new section perf/19.15. It gives the profile of the default engine on Init, the result of each compare, and four designs that did not make the check faster (#322).

## [0.8.16] - 2026-11-30

### Added

- Engine V, the value engine of spec perf/19. It runs only with `--engine V`. It has a value arena with hash-consed values (#298), the evaluation (#299), the inference and the equality (#300), and the complete whnf and equality rules (#309). Engine V only accepts. When it declines a check, the default engine does the check, so the default verdicts do not change.
- The subcommand `rulean stats` gives the export measures of spec perf/20.4 (#302, #303).
- The report gives the frozen nodes of the parse and the growth for each kind of declaration (#304).
- The theorem tier of spec perf/20.5.1. The parse does not make a node for an expression line that only the value of one theorem reaches. The check of the theorem reads these lines again into the scratch tier (#308).

### Changed

- The in-process kernel uses engine F, as `rulean check` does (#281).
- The store uses the free kind codes as more blocks of `App`, so the frozen tier can hold more than 2^27 applications (#294).
- The session copies fewer nodes into the frozen tier (#306).
- Engine V keys its memos on the pruned environment (#305), follows `is_def_eq_whnf` after lazy delta (#310), applies lambda and pi telescopes in one step (#312), interns neutral values in one step (#313), compares the arguments first and keeps a memo for atoms (#315). On Init, the run of engine V with `--report` goes down to 52.6 G instructions.
- The check computes the axiom tally only when the JSON report or `--axioms` needs it (#314).
- The parsers make an application node without the front cache of `mk_app`, because each export line makes a new node. On Init, the parse goes from 8.6 G to 8.3 G instructions (#315).

### Fixed

- The frozen table can take a load of 3/4 near the memory budget. Before this change, the doubling of the table went above the budget on Mathlib (#295).

### Documentation

- The spec has the new sections perf/18 (the rival benchmark), perf/19 (engine V) and perf/20 (the memory of the export terms) (#297, #301, #307).

## [0.8.15] - 2026-11-29

### Added

- The report has the object `memory`. It gives the budget of `--max-memory`, the estimate of the checker, the parts of the store and the bytes of the growth that made the store full (#290).

### Changed

- The memory measure of the store counts the frozen tier arrays by their lengths and the other arrays by their capacities (spec perf/16). The frozen tier never shrinks, so the tail of such an array past its length is not resident. Before this change, one growth of a frozen array added 3072 MiB to the estimate, and the Mathlib check stopped with a full store. On the std export, the measure goes from 912 MiB to 827 MiB, and the resident memory is 770 MiB (#292).
- The session does not copy a term into the frozen tier if the copy makes the store go over its budget (#291).

### Fixed

- A sequential check stops with the resource failure and gives the declaration when the store becomes full during the check of that declaration (#290).

### Documentation

- The spec has the new section perf/16, and spec 05.11.1 gives the new measure (#292).

## [0.8.14] - 2026-11-29

### Added

- `rulean pack --keep NAME` writes only the declarations that the named declarations need. More than one `--keep` is allowed. The corpus workflow has the step `slice`, which writes such a file from the Mathlib export (#285).
- The report gives `f_over` and `r_over` in `engine` (#287).

### Changed

- The engine R steps of an engine F query, such as proof irrelevance, have a limit of 2^20 heartbeats and 2^22 new terms. At the limit, engine R decides the query. On `CategoryTheory.Sheaf.H` of Mathlib, engine F used 10.7 M delta steps of engine R in one query and the check stopped with `MemoryLimit`. With the limit, the closure of this declaration checks in 49.7 s of user time, against 87.3 s with engine R only (#287).
- A try that does not decide a query does not count its heartbeats, so the heartbeats of a query are the heartbeats of the engine R query that decides it (spec 09.6.4) (#287).
- The workers of `rulean check --threads` share the frozen store of the main checker, and they do not copy the environment (#282, #286).
- The in-process kernel looks up a constant at its first use, and `add_decl` has one pass with the limit of the call (#280).
- The input digest is computed on a second thread while the main thread parses the export (#283).

### Fixed

- The `wide` build of `pack --keep` (#287).
- The extraction of the core crates: the trait `Base` no longer gives a `Store` (#288).

### Documentation

- The spec has the new sections perf/13, perf/14 and perf/15 (#282, #284, #287).

## [0.8.13] - 2026-11-29

### Changed

- Engine F is the default engine of `rulean check`, for conversion only. The inference of engine F runs only with `--engine F`, because row O6 of spec 05.7.3 has no lemma. `--engine R` gives engine R only (#277).
- The engine R try before engine F has a limit of 32768 heartbeats and 262144 new terms. With the default engine, `rulean check` uses about as many instructions as engine R on Init and on Std, and 36 of the 42 perf tests are at most 6.0 G in place of 34 (#276, #277).
- `term_walk` uses a small set that stays in the first level cache (#272).
- The first check of engine F tests the same handle before the caches (#273).
- Each session slot is one record, so a lookup reads one cache line (#274).
- The report counts the confirmations of engine R for each rule pair of the confirm set (#275).

### Documentation

- The spec has the new sections perf/11.24 to perf/11.28 (#272, #273, #274, #275, #276, #277).

## [0.8.12] - 2026-11-28

### Changed

- The quick check does not note again a definitional equality pair that it found known (#254).
- Engine F checks only a deep type or a deep value. The walk that finds a deep term reads at most 256 nodes (#256, #269).
- Engine R and engine F reuse the vectors of their hot paths, and `promote` reuses its map and its stack in the session (#257, #259).
- `infer_lambda` keeps the domains of the binders and does not infer them again (#264).
- The hot path of engine F does not call `malloc`. `g_wrapper` takes its argument vector from the pool (#267, #268).
- In engine F mode, engine R tries each shared query first with a budget of 1024 heartbeats and 1024 new terms. If the budget is used, engine F takes the query (#270).
- With these changes, engine R uses about 79.5 G instructions on Init in place of 90.9 G, and engine F uses about 82.6 G. The total of the perf tests with engine F is about 105.4 G.

### Fixed

- The extract job of CI and the work baseline are correct again (#262, #265).

### Documentation

- The spec has the new sections perf/11.18 to perf/11.23 and the new spec perf/12, the check from first principles (#255, #258, #261, #263, #266, #270).

## [0.8.11] - 2026-11-27

### Changed

- The session keeps check-mode inference results of safe declarations. For a term with a level parameter, the key also has the level parameters of the declaration.
- A session key can have free variables if the declaration has no let binder until that point. This applies to inference, `whnf_core`, `whnf` and the successful definitional equalities. A scratch key is copied into the frozen tier at the commit.
- The budget of these copies is 10% of the scratch nodes of the declaration.
- A new store flag marks the terms with a binder. A term without a binder is alpha-equal only to itself, so `canon` and `expr_equal` stop at once for it.
- With these changes, engine R uses 90.9 G instructions on Init in place of 137.2 G, and 160.7 G on Std in place of 226.0 G. The peak memory of Init goes from about 590 MB to about 1000 MB.

### Documentation

- The spec has the new sections perf/11.11 to perf/11.17. They record the confirm set, the profile of engine R, the probes of R1, R2 and R3 that did not help, and the session changes of this release.

## [0.8.10] - 2026-11-27

### Changed

- Engine G reads the operands of a `Nat` operation in place and does not copy them. Karatsuba uses the subtractive form, writes the result in place and starts at 48 limbs. The shifts and `land` do not copy the input, and the schoolbook loop does four rows in one pass. `gf3-matrix-product` uses 15.95 G instructions in place of 17.77 G. Init and Std do not change.

### Documentation

- The spec has the new section perf/10.9 on the large numbers of engine G, with the profile and the measures of each step.
- The spec has the new section perf/11.10 with the probes on engine R that did not help.

## [0.8.9] - 2026-11-27

### Changed

- Engine R gives two closed values of a data type to engine G in lazy delta, after 16 steps on a pair with no result (`ground_cmp`). Engine G computes the two values and stops at the first difference, so the step only refutes. `ite-taken-branch-bad` uses 4.55 G instructions in place of 15.81 G, and the perf suite uses 135.7 G in place of 148.0 G.
- Engine G keeps a record of each application with the kind of each argument, and it fuses the trivial steps. `magma-list-deep-n36` uses 37.2 G instructions in place of 41.4 G, and the perf suite uses 129.5 G in place of 135.7 G.
- Engine G opens the wrappers in the body of a definition one time, before it computes the definition. The matchers, `casesOn` and the `_sparseCasesOn` helpers are wrappers. `magma-list-deep-n36` uses 28.1 G instructions in place of 37.2 G, and the perf suite uses 118.4 G in place of 129.5 G.
- Engine R has a certain refutation for open terms with rigid heads at a data type (`certain_ne`). Lazy delta does not compare the arguments of the same head if a pair of arguments is certainly not equal, and it unfolds the two terms. `loop-unfolded-once-bad` uses 1.39 G instructions in place of 9.37 G, and the perf suite uses 110.6 G in place of 118.4 G. Init does not change.
- The collector of engine G makes the to-space with the full size of the from-space. `magma-list-deep-n36` uses 27.9 G instructions in place of 28.3 G.
- Engine F declines a value with more than 64 distinct nodes and no chain of more than 64 nested binders, and engine R checks it. Above 256 nodes, the queries of the declaration use engine R only. The type check uses the same limit. Init with `--engine F` uses 138.3 G instructions in place of 208.9 G, and the perf suite uses 108.5 G in place of 110.6 G.

### Documentation

- The spec has the new part perf/10 on engine G, with the plan of steps G4 to G9 and the measures of each step.
- The spec has the new part perf/11, with a new profile of Init, the rule that picks the engine for each declaration, and the measures of Std that keep engine R as the default engine.

## [0.8.8] - 2026-11-27

### Added

- Engine G, a call-by-need machine for closed terms of the type `Bool` or `Nat` (spec perf/10). It reads the terms of the store directly, it keeps the value of each definition for the full declaration, and a copying collector frees the heap in long loops. Engine R uses it for a closed query against a `Bool` or `Nat` scalar. The perf suite uses 178.3 G instructions in place of 449.2 G, `magma-list-deep-n36` uses 46.5 G in place of 153.2 G, and `magma-list-pair-n21` uses 13.3 G in place of 89.6 G.

### Changed

- Engine G keeps a direct-mapped cache of the resolved constants and recursors, and of the cells of the closed arguments. The perf suite uses 170.2 G instructions in place of 178.3 G. The work baseline of Init is now 211.5 M, and the baseline of Std is 335.5 M.
- With engine F, `is_def_eq_shared` is true at once for the same handle, and it gives a closed query against a scalar to engine G. In conversion, engine F reads a value back as a closed term (at most 64 nodes) when the other value is a scalar, and engine G answers the query. `gf3-matrix-product` uses 18.2 G instructions in place of 40.1 G.
- The schoolbook product of `rulean-nat` does two rows in one pass. The other limb loops write by index into a zeroed vector, so the compiler removes the bound checks. The perf suite uses 148.0 G instructions in place of 170.2 G.

## [0.8.7] - 2026-11-27

### Changed

- `Store::node` is always inlined. Each term read was a call that made the full `Expr` value in memory, and the caller then matched on it again. On Init with one thread, engine R uses 151.5 G instructions in place of 164.6 G, and engine F uses 211.5 G in place of 223.5 G.
- `Lossy::put` is always inlined, and the first allocation of its slots is a cold function. On Init with one thread, engine R uses 144.5 G instructions in place of 151.5 G, and engine F uses 208.6 G in place of 211.5 G.
- In check mode, `infer_app` infers the type of the head of an application one time, and not the type of each partial application. It instantiates the domain of each binder with the arguments before it, and the body of the pi type one time at the end. The checks and their order do not change. On Init with one thread, engine R uses 140.7 G instructions in place of 144.5 G.
- Engine F compares a `Nat` literal with an application of `Nat.zero` or `Nat.succ` in lazy delta, as engine R does with `is_nat_zero` and `is_nat_succ`. Before, engine F found `5` and `Nat.succ x` not equal, and engine R then checked the full query again. On Init, engine F gives 904 "not equal" hints in place of 1,585. The count of instructions does not change.
- Engine F has structure eta in conversion (`try_eta_struct`). `S.mk p1 .. pn` and `t` are equal if the types are equal and `t.i` and `pi` are equal for each field. The type check reads both values back and uses engine R, so the rule is in the confirm set. Before, engine F found `Array.mk (Array.toList x)` and `x` not equal. On Init, engine F gives 374 "not equal" hints in place of 904, and engine R confirms 15,518 answers in place of 13,972. The run uses 209.9 G instructions in place of 208.9 G.
- Engine F has the rule for unit-like types in conversion (`is_def_eq_unit_like`). Two values of a structure with one constructor and no fields are equal if their types are equal. The rule reads both values back and uses engine R. On Init, engine F now gives no "not equal" hint that engine R finds wrong. `perf/loop-unfolded-once-bad` uses 9.3 G instructions in place of 17.2 G, and Init uses 210.0 G in place of 209.9 G.

## [0.8.6] - 2026-11-27

### Changed

- The regions of the engine F arena can remove at most 2^13 values in one declaration, in place of 2^18. Engine F then stops sooner on a declaration that it cannot finish, and engine R checks it. On Init with `--engine F` and one thread, the run uses 249.5 G instructions in place of 264.9 G.
- A new value key walks the table of value keys one time, in place of two times (a lookup and then an insert). On Init with `--engine F` and one thread, the run uses 246.1 G instructions in place of 249.4 G.
- The read-back of engine F (`quote`) keeps the term of each value in a cache for one top-level call, so a value that a term uses at many places is read back once. On Init with `--engine F` and one thread, the run uses 243.5 G instructions in place of 246.1 G.
- `f_conv_top` uses one cache for the read-back of the two values of a query, so a sub-value that both values share is read back once. On Init with `--engine F` and one thread, the run uses 242.9 G instructions in place of 243.5 G.
- The table of value keys keeps each key and its number in the slot of the hash table, so a lookup reads one place in memory in place of two. On Init with `--engine F` and one thread, the run uses 236.5 G instructions in place of 242.9 G.
- The caches of the checker (`Memo`) keep each key and its value in the slot of the hash table, so a lookup reads one place in memory in place of two. On Init with `--engine F` and one thread, the run uses 225.9 G instructions in place of 236.5 G, and the perf suite uses 510.1 G in place of 525.1 G.
- `c_unfold_key` and `c_force` keep a result and its bits of `f_bits` in one entry, in place of two, and `unfold_glued` looks up its cache before it makes the body of the definition. On Init with `--engine F` and one thread, the run uses 223.5 G instructions in place of 225.9 G.

## [0.8.5] - 2026-11-27

### Changed

- Engine F uses the levels of an application in `never_proof`. A constant whose type ends in a bound variable of type `Sort u`, such as `PSigma.fst`, `ite` or a `casesOn`, is never a proof when `u` with these levels is never zero, and proof irrelevance does not read it back. On Init with `--engine F` and one thread, the run uses 264.9 G instructions in place of 274.7 G.
- Engine F gives each value a structural key (spec 04.12), and two glued values with the same key share one unfolding. On Init with `--engine F` and one thread, the run uses 274.7 G instructions in place of 291.4 G.

## [0.8.4] - 2026-11-27

### Fixed

- Engine F gives each lambda its own local in inference. Before, a lambda with no loose bound variable got the local of an outer lambda with the same domain, and engine F accepted `fun p q => Eq.refl q` as a proof of `p = q`. This bug came with v0.8.3, and only `--engine F` had it.

## [0.8.3] - 2026-11-27

### Added

- The Lean twin has the reordering lemmas of rows O8, O9, O10 and O11 of spec 05.7.3 in `Twin/Step.lean`. These rows change which side gets the next step, so the lemmas have the confluence of the official rules as a hypothesis: the official order decides definitional equality, and the step of engine F keeps it. The lemma of O11 also needs definitional equality to be an equivalence and a congruence for applications.

### Changed

- Engine F inference gives a lambda a pi type that keeps the type of the body as a value under the local of the lambda, and `conv` compares it with a pi type under that local, with no read-back and no new local (spec perf/04.5). Each other read of the type reads the body back once, as before. On the Init export, engine F uses 284.8 G instructions in place of 298.8 G, and accepts 115,537 checks in place of 115,522.

## [0.8.2] - 2026-11-26

### Added

- The Lean twin has the reordering lemma O12 of spec 05.7.3 (`lazyDelta_same_unfold` and `conv_same_unfold`). For the same head with a definition, the official order gives "equal" when the two unfoldings are the same term, if its comparison of the arguments gives an answer. If that comparison has no answer with any fuel, the official order has no answer, and engine F gives "equal". The lemma states this hypothesis.

### Changed

- `whnf_core` of engine R keeps the arguments of an application on a stack of the worker in place of a new `Vec` for each call, and the delta step copies the levels of a constant only when its caches have no entry (spec perf/04.3 A9). On the Init export, engine F uses 298.8 G instructions in place of 309.8 G, and engine R uses 172.3 G in place of 184.9 G.
- In lazy delta, engine F unfolds both sides of the same regular head before it compares the arguments, and two unfoldings of the same form are equal (row O12 of spec 05.7.3). A `Nat` operation is not unfolded first, because the `Nat` extension evaluates its arguments. On `perf/short-circuit-and`, engine F accepts all checks with 1.07 G instructions in place of 77.3 G, because `false && a` and `false && b` both unfold to `false`, and the open terms `a` and `b` are not compared. On `perf/discarded-argument` and `perf/discarded-argument-match`, engine F uses 0.03 G in place of 0.46 G and 0.84 G. On the Init export, engine F accepts 115,254 checks in place of 115,262, the steps are 697.7 million in place of 691.3 million, and engine R confirms 12,955 equalities in place of 12,995.
- Engine F sets a mark in its value arena at the start of each top query of conversion (spec perf/04.3 A4). When the arena is more than half full, the end of the query removes the nodes made after the mark, empties the older slots that got such a node, and removes the new entries of `c_force`. The regions of one declaration can remove at most 2^18 values. On the Init export, the checks of engine F that stop on a full arena went from 617 to 349, and engine F used 309.8 G instructions in place of 308.3 G.

## [0.8.1] - 2026-11-26

### Changed

- Engine F has an offset rule in lazy delta (row O11 of spec 05.7.3). It views each side as `x + k` for a literal `k`, and two sides with the same offset and equal bases are equal. On `perf/unfold-before-literal-fallback`, engine F accepts all 68 checks with 0.036 G instructions in place of 89.5 G, because `(slowA + 1) + (1 + 0)` and `slowA + (2 + 0)` both have the base `slowA` and the offset 2. On the Init export, engine F accepts 4 more checks, and the steps are 691.3 million in place of 692.4 million.
- In lazy delta, engine F unfolds the other side first when one side is a binary `Nat` operation whose argument is not yet a literal (row O10 of spec 05.7.3). On `perf/unfold-before-literal`, engine F accepts all 68 checks with 0.018 G instructions in place of 89.6 G, because both sides reach `Nat.add slowA _` before the `Nat` extension evaluates `slowA`. On the Init export, the steps and the answers of engine F do not change.
- Engine F reduces the structure of a projection without delta when a delta step of conversion evaluates the projection, as `whnf_core` with cheap projections in the official kernel, and conversion compares two projections by their structures before it unfolds them (spec 05.4.2 and row O9 of 05.7.3). On `perf/proj-applied-struct`, engine F used to fill its arena, and the test now uses 0.046 G instructions in place of 86 G. On the Init export, the steps change by less than 1 percent, and engine F accepts 115,258 checks in place of 115,257.
- The `Nat` extension of engine F reads the literals of the argument values and makes no term for the application (spec perf/04.8). On the Init export, engine F uses 279.3 G instructions in place of 282.7 G. The answers do not change.
- Lazy delta in engine F unfolds the side with the smaller height first when that side has the other side as an argument, as in `ite c a b =?= a` (row O8 of spec 05.7.3). On `perf/ite-taken-branch`, engine F used to fill its arena, and the test now uses 1.39 G instructions in place of 87.7 G. Row O8 has no twin lemma yet.
- Engine F checks an argument of the form `eagerReduce _ _` and does not give the declaration to engine R. The hint sets the eager mode of engine R for the query, which engine R uses if it confirms the answer.
- Engine F keeps a `Nat` literal below 2^63 in the value itself and uses machine arithmetic on two such numbers (spec perf/04.8). A result that does not fit becomes a literal in the store. On the Init export, engine F uses 279.2 G instructions in place of 279.3 G. The answers do not change.
- Engine F compares two values of the same term on the values of the environment that the term reads, and not on the full environment (spec perf/04.3 A6). On the Init export, engine F uses 282.7 G instructions in place of 286.0 G, and engine R confirms 12737 answers in place of 13207. The answers do not change.
- Engine F infers the type of a projection, a literal and a free variable itself, and not through engine R (spec perf/04.5). For a structure in `Prop`, engine R decides only `is_prop` of the field type, as one query on its read-back. On the Init export, engine F accepts 115085 of 115872 checks in place of 115082, and the count of instructions does not change by more than the noise. The answers do not change.
- Engine F keeps the domain of a binder as a suspended value when the domain is not an atom, so an unfolding that applies a lambda does not evaluate its domain (spec perf/04.3 A5). `Store::node` also inlines its node read. On the Init export, engine F uses 285.9 G instructions in place of 312.8 G, and engine R uses 185.0 G in place of 188.1 G. The answers do not change.
- The memos of the term walks (`instantiate`, lift, abstract, the occurrence test, level instantiation and term equality) are fixed caches with 2^13 slots, and `mk_app` has a front cache with 2^16 slots (spec perf/04.3). On the Init export, engine R uses 182.4 G instructions in place of 227.0 G, and engine F uses 312.8 G in place of 340.0 G. The answers do not change.
- Engine F evaluates an application argument that is an application, a projection or a `let` only when a rule reads it (spec perf/04.3 A5). On Init the check uses 340.0 G instructions in place of 343.8 G.
- The checker keeps the free variable term of each level of the local context, and the read-back of engine F uses it in place of a new intern (spec perf/04.3 A9). On the Init export, engine F uses 342.1 G instructions in place of 348.9 G, and its answers do not change.
- In an iota step, engine F reads the major premise back for structure eta only if the inductive type is a structure without recursion and indices (spec perf/04.3 A3). On the Init export, engine F uses 348.9 G instructions in place of 359.9 G, and its answers do not change.

## [0.8.0] - 2026-11-26

### Changed

- Each declaration keeps the result of the level instantiation of a term of a constant in the cache `c_lps` (spec perf/04.3). The iota step of a recursor and `infer_constant` use it in both engines. On the Init export, engine F uses 359.9 G instructions in place of 402.3 G, and its answers do not change.
- Engine F reads the arguments of a spine onto one stack of the worker, and not into a new `Vec` for each spine (spec perf/04.3 A9). On the Init export, engine F uses 402.3 G instructions in place of 428.3 G, and its answers do not change.
- In the inference of engine F, a "not equal" answer of a `conv` query is a hint (spec perf/04.3 A2). Engine R decides that query on the read-back terms, and engine F continues if engine R gives "equal". Before, engine R checked the full declaration again. On the Init export, engine F now accepts 114907 of 115872 checks in place of 114129, and the run uses 428.3 G instructions in place of 428.9 G.
- The cache of a mirror of `rulean-ffi` also keeps the empty tables of the objects that are not persistent (spec 09.6.3). A converter of `Converter::with_cache` takes them at its start and gives them back empty at its end, so the next `add_decl` call does not make the tables and make them larger again. A table with a capacity of more than 65536 entries goes away at the end of its call. On `tests/elab/treeMap2.lean`, the median of the conversion of the declarations in 6 runs was 23.2 ms, and 24.3 ms without this change.

### Added

- The fast path of the NDJSON parser reads a number of at most 7 digits from one word of 8 bytes (spec perf/05.3), and it checks the next id first (spec perf/05.4). On the Init export, the parse uses 7.84 G instructions in place of 8.86 G.
- The fast path of the NDJSON parser compares its fixed texts 8 bytes at a time (spec perf/05.3). On the Init export, the parse uses 8.86 G instructions in place of 9.69 G.
- The new call `Store::reserve_exprs` makes room in the table of the frozen expressions before a parse, and `rulean check` gives it an estimate from the size of the input file (spec perf/05.5). The digit loop of the fast path is shorter too (spec perf/05.3). On the Init export, the parse uses 9.69 G instructions in place of 10.85 G, and the bytes of the store do not change.
- The NDJSON parser reads the name, level and expression lines of lean4export on a template fast path (spec perf/05.3). Each line that does not have the exact form goes to the general parser, so the result does not change. On the Init export, the parse uses 10.85 G instructions in place of 27.97 G. The function `parse_export_with` and `Stream::set_fast` turn the fast path off, a test and the fuzz target `ndjson_fast` compare the two paths, and the profile workflow has the engine choice `parse` for a profile of the parse alone.
- The script `scripts/kbench.sh` runs rulean (engines R and F) and the popular kernels of a Lean toolchain (nanoda, con-ron and the official `leanchecker`) on one export with one thread, and prints the instructions and the peak memory of each kernel (spec perf/07.3). On macOS it uses `/usr/bin/time -l`, and on Linux it uses `perf stat`. The new file `docs/bench/kernels.md` records its counts on the Init export.
- The JSON report has the new object `probes` with the counts of the lookups in the expression tables of the store: the lookups, the slots that they read, the full comparisons and the hits (spec perf/05.5). On the Init export with engine R, a lookup reads 1.16 slots on average, so the table does not cluster. The spec now says this, and it says that the time profiles of 03.3 are shares of the cycles and not of the instructions. It also corrects 03.4: engine F gives a whole declaration to engine R for 1.5% of the checks, not for a third of its queries.
- The performance part of the spec, `docs/spec/perf/`. It sets the goal of 10 times fewer instructions than each popular kernel (the official stable and nightly kernels, lean4lean and nanoda), gives the targets from the Arena results of 2026-11-25, the measurements and profiles of rulean on the Init export, a new design of the check, the parse and the in-process kernel, and the milestones M8 to M10.
- The workflow `mathlib` has the input `beats`. With it, each part sets `RULEAN_DUAL_BEATS`, so the dual-kernel build records the heartbeats of the two kernels for each declaration of Mathlib in `out/beats.txt`, and the summary of the part gives their sums (spec 09.6.4 and 11.3.1). The first run of the workflow, without the input, built Mathlib v4.36.0 in one part with no error, and the two kernels gave the same result for each of 622410 declarations.

### Fixed

- The dual-kernel build writes each line of the file of `RULEAN_DUAL_BEATS` in one write. Before, `writeln!` could write a line in more than one part, so the lines of two `lean` processes of a parallel build could mix in the file.

## [0.0.19] - 2026-11-25

### Changed

- Each mirror of `rulean-ffi` keeps a cache of the handles of the persistent objects that its conversions made (spec 09.6.3). A persistent object, for example an object of an imported `.olean` file, has the reference count 0, and the runtime does not free it or change it. Thus the next `add_decl` calls use the handle and do not read the object again. The new type `conv::Cache` and the new function `Converter::with_cache` give the cache to a converter. The walk of an expression is now in post order and reads the header of each object one time, and it does not record an object with the count 1. On `tests/elab/treeMap2.lean`, the conversion of the imported constants used 17.2 ms and 17.3 ms in 2 runs, and the build without these changes used 24.0 ms and 25.2 ms. The conversion of the declarations did not change.

### Added

- The manual workflow `mathlib` builds Mathlib v4.36.0 from its source with the dual-kernel build on Linux (spec 11.3.1). The new script `scripts/mathlib-build.sh` runs `lake build Mathlib` with a time limit, and the workflow continues the build in up to 6 parts, because one CI job has a limit of 6 hours. Each lean process stops if the two kernels give different results, so a build with no error shows that Mathlib builds with rulean as its kernel.
- `scripts/lean-build.sh` makes the `lean` binary with rulean as its kernel on Linux too (spec 09.6.2). The Linux release of Lean uses libc++ and has no headers of libc++, so the script compiles the shell with `clang++ -stdlib=libc++` and links the static libc++ of the release. The CI job `lean-build` now runs on macOS and on Linux, and on the two systems the smoke test gives the same output with the `lean` of the release, the new `lean` and the dual-kernel build.
- The dual-kernel build measures the heartbeats of the two kernels (spec 09.6.4). If the environment variable `RULEAN_DUAL_BEATS` gives a file name, each `addDecl` that the two kernels accept writes the count of rulean, the count of the C++ kernel and the name of the declaration to the file. The new function `Kernel::cpp_beats` of `rulean-ffi` finds the count of the C++ kernel with a binary search on the limit. The search sets the heartbeats of the thread to 0 before each try, so use the variable only to measure. On 322 tests of `tests/elab`, rulean counted 66% of the heartbeats of the C++ kernel for 12339 declarations, and no declaration had a count of rulean above the C++ count.

### Fixed

- The in-process kernel uses the bound of `LEAN_NAT_MAX_SIZE` for `Nat` literals, as the C++ kernel does (spec 09.6.4). Before, rulean always used the default bound of 128 MiB, so with a smaller value it accepted a literal that the C++ kernel refused. The faults of the bound now give the messages of the C++ kernel. The checker has the new field `nat_max`, and `rulean-ffi` has the new function `kernel::nat_max_size`, which reads the value as `strtoull` does. The test `tests/elab/nat_size_limit.lean` of the Lean suite gave a different result with the dual-kernel build, and now it gives the same output as the C++ kernel.
- Engine R keys the caches of `infer_type`, `whnf_core` and `whnf` with terms that are equal up to binder names and binder info, as the C++ kernel does with `is_equal` (spec 05.5). Before, two terms that differed only in binder names had different keys, so engine R missed cache hits of the C++ kernel. The first calibration with `RULEAN_DUAL_BEATS` found 29 declarations where rulean counted more heartbeats than the C++ kernel, for example `Impl.size_balanceLErase` with 5346 heartbeats of rulean and 4675 of the C++ kernel. Such a declaration could time out with rulean and not with the C++ kernel, and that is not deviation D2. After the fix, the calibration found none.

## [0.0.18] - 2026-11-25

### Changed

- The mirrors of a pool share the names of the constants that made a check run again after a missed lookup (spec 09.6.3). Before, each new mirror missed the same constants, and its check ran again for each one. Now the walk of a mirror also starts from these names. On `tests/elab/vcgenSepLogic.lean`, 2 runs had 110 and 111 checks that ran again and a check of 769 ms and 733 ms. The build without this change had 203 and 209 checks that ran again and a check of 1197 ms and 1258 ms.
- The timing line of `RULEAN_FFI_TIMING` gives the time of the checks that ran again, and the count of the checks that ran again after a lookup of a name that the mirror did not have (spec 09.6.3). On `tests/elab/vcgenSepLogic.lean`, 703 ms of 1249 ms of the check were in these checks, and 156 of the 196 checks that ran again were after a missed lookup.
- A check with a cancel token runs on a worker thread that stays after the check (spec 09.6.3). Before, each check made a new thread with a stack of 1 GiB. Now a call makes a new thread only if all the worker threads have a check.
- The kernels of all the threads of the exported library share one pool of mirrors (spec 09.6.3). Before, each thread had its own mirror, so each thread converted the imported constants that its checks used. Now an `add_decl` call takes a free mirror from the pool, so the process has one mirror for each call that runs at the same time. The new type `MirrorPool` and the new function `Kernel::share_mirrors` of `rulean-ffi` give the pool to a kernel. A kernel with a pool marks each `ConstantInfo` object that a mirror keeps as shared between threads, with the new function `Runtime::mark_mt`. On the smoke test of the CI job `lean-build`, 3 runs converted between 4550 and 4998 constants, and the build without the pool converted between 7578 and 8250. The mirror took 76 ms to 88 ms, and before it took 133 ms to 151 ms.

### Fixed

- The check of a nested inductive type does not stop the process if the mirror does not have a constructor or a type of the block of the nested type. Before, the lazy mirror of 0.0.17 could leave out these constants, and the thread of the check stopped with a panic at `Env::at`. The check now gives the fault `UnknownConst`, and `add_decl` loads the constant and runs the check again. 7 tests of the Lean suite stopped with this panic, for example `tests/elab/structuralMutual.lean`.

## [0.0.17] - 2026-11-25

### Changed

- The mirror of `rulean-ffi` converts only the constants near a declaration (spec 09.6.3). Before, each `addDecl` walked all the constants that the check could use, and a thread converted about 36000 imported constants for the smoke test of `lean-build`. Now the walk goes at most 3 steps from the constants of the declaration. `Env::find` of `rulean-core` records the names of the lookups of the check, and after the check the mirror compares each name with the Lean environment. If a lookup does not agree, the mirror removes the new constants of the check, walks from the names of these lookups, and checks the declaration again. A lookup that finds no constant for a name that the mirror does not know stops the check with the new fault `ErrorKind::Missed`, and the first pass has a limit of 10^6 heartbeats that grows 10 times after each pass that stops at it. In 3 runs of the smoke test on a machine with other work, the mirror converted between 5806 and 7826 constants and used between 150 ms and 286 ms, and the check used between 111 ms and 248 ms. The build before this change used between 7489 ms and 12555 ms for the mirror at the same time.
- `Env::find` and `Env::contains` of `rulean-core` take `&mut self`, because they record the name of the lookup when the record is on. The new function `Env::peek` gives the slot with no record. The new functions `Env::record_start`, `Env::record_stop`, `Env::take_record`, `Env::missed`, `Env::known_reset` and `Env::mark_known` control the record. The checker stops with `ErrorKind::Missed` at the next heartbeat if `Env::missed` is true.
- The counts and the conversion time of `rulean_ffi::kernel::timing` are for `add_decl` only. Before, they also had the walks of the term functions.

### Fixed

- `Env::truncate` of `rulean-core` removes the record of the quotient constants if it removes them.
- `rulean-ffi` gives the texts of the C++ kernel for three more rejections. A use of an unsafe constant gives "invalid declaration, it uses unsafe declaration 'N'", and a use of a partial constant gives "invalid declaration, safe declaration must not contain partial declaration 'N'". A constructor with a return type that is not valid gives "invalid return type for 'C'", and a duplicate constructor name gives "duplicate constructor name 'C'". Before, rulean gave its own text for these rejections, and the tests `elab_fail/2125`, `elab_fail/partialIssue` and `elab_fail/sanitychecks` of the Lean suite gave a different output. For the fault `BadCtor`, `Fault::ty1` of `rulean-core` now has the return type of the constructor if the return type is not valid.

## [0.0.16] - 2026-11-25

### Added

- `Kernel::elab_add_decl` and `Kernel::elab_add_decl_without_checking` of `rulean-ffi` and the exported symbols `lean_elab_add_decl` and `lean_elab_add_decl_without_checking` (spec 09.6.2). The elaborator of Lean v4.36.0 adds each declaration with `lean_elab_add_decl`, which is C++ code that calls the C++ kernel directly. The rulean functions take the kernel environment of the `Lean.Environment`, check the declaration with rulean, and give the new kernel environment to `lean_elab_environment_update_base_after_kernel_add`, as the C++ functions do. The test `dual` gives three declarations to the C++ functions and to rulean and requires the same verdicts, exceptions and constants.
- The script `scripts/lean-build.sh` makes a `lean` binary of Lean v4.36.0 with rulean as its kernel, on macOS (spec 09.6.2). It renames the kernel symbols of `libleancpp.a` of the release with the suffix `_cpp`, and links the static libraries of the release with the static library of `rulean-ffi`. The CI job `lean-build` runs `tests/lean-build/smoke.lean` with the `lean` of the release and with the new `lean`, and requires the same output.
- The dual-kernel build of spec 11.3.1. `scripts/lean-build.sh --dual` makes a `lean` binary that calls the C++ kernel and rulean on each declaration and each term function, and stops if the results differ. The new feature `dual` of `rulean-ffi` enables this mode. `Kernel::compare_add` and `Kernel::compare_term` compare two results: the verdicts, the constructors of the exceptions, the result of `isDefEq`, and the constants of an inductive block. A timeout of the C++ kernel, and an interruption of either kernel, agrees with each result of the other kernel. The test `dual` checks that the functions find no difference for the test declarations and terms, and that they find a made difference. The CI job `lean-build` runs `tests/lean-build/smoke.lean` with the dual-kernel build.
- `Kernel::add_decl` of `rulean-ffi` records the kernel diagnostics of `set_option diagnostics true` (spec 09.6.4). The new fields `Checker::diag_on` and `Checker::diag` of `rulean-core` count the unfolds of each constant at the steps where the C++ kernel records them: the unfold of a definition or a theorem, and the step of a recursor or a quotient constant. If the diagnostics of the environment are enabled, rulean records the counts with `lean_kernel_record_unfold` and puts them into the new environment. The test `elab/ack` of the Lean suite now gives the counts of the C++ kernel, and the smoke test of the CI job `lean-build` compares the counts of a theorem.
- The script `scripts/lean-suite.sh` runs the tests of `tests/elab` and `tests/elab_fail` of the Lean source with the `lean` of the release and with the `lean` of `scripts/lean-build.sh`, and compares the output and the exit code of each test (spec 09.6.5).
- `rulean-ffi` measures the time of each part of `add_decl` (spec 09.6.3). `rulean_ffi::kernel::timing` gives the sums for all the threads, and if the environment variable `RULEAN_FFI_TIMING` has a path, the process adds the line of `Timing::report` to that file at exit.

### Changed

- The mirror of `rulean-ffi` replaces a constant that the Lean environment has with a different object, and removes a constant that the Lean environment does not have (spec 09.6.3). Before, each of these constants made a new mirror, which converted all the imported constants again. The new function `Env::remove` of `rulean-core` removes a constant. `MirrorStats` and `Timing` have the new counts `replaced` and `removed`, and `Timing` also has `rebuilds`. On the smoke test of the CI job `lean-build`, 3 runs made no new mirror after a stale constant. Two runs before this change made 16 and 18.
- The mirror of `rulean-ffi` converts the imported constants in less time (spec 09.6.3). The tables of the conversion and the sets of the walk use a multiplicative hash in place of SipHash, one walk uses one converter, and the lookup of a constant of the mirror uses the `Name` object of its `ConstantInfo`. On the smoke test of the CI job `lean-build`, the mirror used 8410 ms before and between 1576 ms and 3767 ms after, on a machine with other work.

### Fixed

- The local context of a kernel exception has only the free variables in scope at the fault, as in the C++ kernel (spec 09.6.4). Before, it had each free variable of the check, also the free variables of the binders that the check had left, of engine F, and of the nested steps of an inductive block. Lean then printed a free variable as `w✝⁷` in place of `w`. The new list `Checker::scope` of `rulean-core` has the free variables in scope. The tests `elab/issue_14576` and `elab/issue_14576_min` of the Lean suite now give the output of the C++ kernel.
- Primitive pinning accepts the axiom form of a target (spec 05.8). In a file with `module`, the elaborator adds `Nat.gcd`, `Nat.land`, `Nat.lor` and `Nat.xor` as axioms, because their bodies are not exposed. The C++ kernel reduces these constants by name, but rulean turned off the extension, and a proof such as `Nat.ne_of_beq_eq_false (Eq.refl false)` failed. The new table `pin_axiom_v4_35.in` has the digest of the axiom form of each target, and `scripts/pin-digests.py --axiom` makes it. The CI job checks the table.
- The term functions of `rulean-ffi` accept a local context with metavariables (spec 09.6.4). The conversion skips a local declaration whose type or value has a metavariable, and a term that uses the local gets the fault of the conversion. A level metavariable in a term becomes the reserved universe parameter `_rulean_lmvar.N`, and the result has the original level metavariable. The local context of an exception starts from the `LocalContext` of the call, so it has the skipped locals.
- `Kernel::add_decl` of `rulean-ffi` gives `declHasMVars` and `declHasFVars` for a declaration with a metavariable or a free variable, in place of `other` (spec 09.6.4). The exception has the name of the constant and the term of the first part with one, in the order of the checks of the C++ kernel. The new `conv::decl_vars` finds this part. The test `dual` gives 7 such declarations to the two kernels and requires the same exception, name and term. The test `impossibleTactic` of the Lean suite now gives the output of the C++ kernel.
- The binder names of a generated recursor follow `Name.appendAfter` of Lean v4.36.0 (spec 06.6). The suffix of a hygienic name goes before its macro scopes, and the suffix of a name with a number as its last part is a new string part. Before, rulean added the suffix at the end of the name, so the type of a recursor of an inductive type with hygienic binders was not the same as in the C++ kernel. The new tests `names` of `rulean-core` have the results of `Name.appendAfter` and `Name.appendIndexAfter` of Lean for 15 names. The test `inductive_pred` of the Lean suite now gives the output of the C++ kernel.
- The term functions of `rulean-ffi` accept a term with a free variable that is not in the local context (spec 09.6.4). The conversion gives the variable a far free variable of the store, which has a level of `rulean_core::expr::FAR_FVAR` or more. The checker gives "unknown free variable" only when it infers the type of the variable, as the C++ kernel does, and the encoder writes the original `FVarId` back. The test `dual` gives 7 terms with such a variable to the two kernels, and the test `isDefEqProjIssue` of the Lean suite now gives the output of the C++ kernel.
- `Kernel::add_decl` of `rulean-ffi` gives the messages of the C++ kernel for the checks of a mutual block, the reserved prefix `_nested`, an occurrence of an inductive type that is not uniform, and a constructor with too few parameters (spec 09.6.4). Before, the message of `other` was the message of rulean. If an inductive block declares a name two times, for example a constructor `X.rec` of the type `X`, `alreadyDeclared` now has the name that the C++ kernel gives. The tests `kernelMutualDupName`, `mutualLevelParams`, `kernelNestedAuxName`, `issue_14576_nonuniform` and `recconstructorcrash` of the Lean suite now give the output of the C++ kernel.
- The term functions of `rulean-ffi` accept a projection index of 2^31 or more (spec 09.6.4). Before, the conversion stopped at an index of 2^32 or more with "a count or an index does not fit in 32 bits". Now the conversion gives such an index the far index `conv::FAR_PROJ + k`, and the encoder writes the original index back. The checker gives `invalidProj` for a far index, and `whnf` keeps the term, as the C++ kernel does. The test `dual` gives 5 queries with such an index to the two kernels, and the test `kernelProjIdx` of the Lean suite now gives the output of the C++ kernel.
- The `typeExpected` exception of `Checker::is_prop` of `rulean-core` has the type of the term, as in the C++ kernel (spec 09.6.4). `is_prop` gives the fault when the type of a term is not a sort. The C++ kernel calls `ensure_sort` on the type and gives the type in the exception, but rulean gave the term. The new test `is_prop_gives_the_type_in_the_fault` of `rulean-core` checks the term of the fault, and the test `kernel_is_prop_issue` of the Lean suite now gives the output of the C++ kernel.
- `Kernel::add_decl` of `rulean-ffi` uses the recursion limit `max_rec_depth` of the call (spec 09.6.4). Before, rulean ignored the limit. The new field `Checker::max_rec_depth` of `rulean-core` is the limit, and 0 is no limit. The checker counts the depth of `infer_type_core`, `whnf_core` and `is_def_eq_core`, as `scope_rec_depth` of the C++ kernel does, and gives `ErrorKind::DeepRecursion` when the depth is above 16 times the limit. The new test `recursion_depth_limit_stops_the_check` of `rulean-core` checks the limit, and the test `kernelMaxRecDepth` of the Lean suite now gives the output of the C++ kernel.
- `scripts/lean-build.sh` makes `OUT/bin/cadical` a link to the `cadical` of the release, because `bv_decide` runs the SAT solver from the directory of `lean`.

## [0.0.15] - 2026-11-25

### Added

- The mirror of `Kernel::add_decl` of `rulean-ffi` stays between the calls of a thread (spec 09.6.3). Each constant of the mirror keeps a reference to its `ConstantInfo` object, and a call converts only the constants whose object is not in the mirror. If a constant that the check can use is not the same object in the Lean environment, the call makes a new mirror. The checker of the mirror has no session, so the heartbeats of a declaration do not depend on the earlier calls. `Kernel::mirror_stats` gives the counts of converted constants, reused constants and new mirrors. The test `dual` checks that a chain of declarations converts no constant again, that two environments with different constants of the same name get the verdicts of the C++ kernel, and that the heartbeats are the same with a new kernel and with the full mirror.
- `Kernel::add_decl` and the term functions of `rulean-ffi` give the `Kernel.Exception` constructors `declTypeMismatch`, `funExpected`, `typeExpected`, `letTypeMismatch`, `appTypeMismatch` and `invalidProj` with their fields, in place of `other` (spec 09.6.4). The local context of an exception is a `LocalContext` object with the free variables of the checker. After a rejection in in-process mode, `Checker::add_decl` of `rulean-core` copies the terms of the fault and the local context into the frozen tier of the store, so the caller can read them. `Fault` has the new fields `ty1` and `ty2` with the types of an `appTypeMismatch` or a `declTypeMismatch`. The new `Checker::local_count`, `Checker::local` and `Checker::dummy` give the local context. The test `dual` gives 10 declarations and 5 terms that the kernels reject, and requires the constructor of the C++ kernel for each one.

## [0.0.14] - 2026-11-25

### Added

- `Kernel::add_decl_without_checking` of `rulean-ffi` and the exported symbol `lean_add_decl_without_checking` (spec 09.6.2). They do what the C++ kernel of Lean v4.36.0 does when `check` is false. An axiom, a definition, a theorem and an opaque constant get no check. A mutual block must not be empty and must be unsafe or partial. An inductive block and the quotient get the full check, as in the C++ kernel. The test `dual` gives each declaration to the C++ function and to rulean and requires the same verdicts and the same declared constants. The CI job `ffi-runtime` checks that the static library exports the symbol.

- `Kernel::is_def_eq`, `Kernel::whnf` and `Kernel::check` of `rulean-ffi` and the exported symbols `lean_kernel_is_def_eq`, `lean_kernel_whnf` and `lean_kernel_check` (spec 09.6.2). They take a `Lean.Environment`, a `LocalContext` and terms, as the C++ functions of Lean v4.36.0 do. The new `Converter::local_context` reads the local declarations of a `LocalContext`, and `Converter::expr` converts a term with free variables of the context. `Encoder::with_fvars` writes a free variable of the store as `Expr.fvar` with its `FVarId`. The test `dual` gives 15 queries in a local context with a `let` declaration to the C++ functions and to rulean, and requires the same results. The CI job `ffi-runtime` checks that the static library exports the three symbols.
- `Checker::mk_local` of `rulean-core` is now public.

- The heartbeat limit of the checker (spec 09.6.4). `Checker::max_heartbeat` of `rulean-core` is the limit, and 0 is no limit. The checker counts one heartbeat for each call of `infer_type_core`, `whnf_core` and `is_def_eq_core`, as `check_system` of the C++ kernel does, and the count starts at 0 for each declaration. Above the limit, the check stops with the new `ErrorKind::Heartbeat`, which is a resource failure. `Kernel::add_decl` of `rulean-ffi` gives the limit `max_heartbeat` to the checker, and a timeout gives `Kernel.Exception.deterministicTimeout`. The test `dual` finds the smallest limit with which each kernel accepts each declaration, and requires that the count of rulean is not above the count of the C++ kernel.

- The cancel token of `Kernel::add_decl` of `rulean-ffi` (spec 09.6.4). With a token, the check runs on a new thread, and the calling thread reads the flag of the token each millisecond. A set token gives `Kernel.Exception.interrupted` at once, and the check continues on its thread until it ends, and its result is discarded. Without a token, the check runs on the calling thread as before. The test `dual` gives each accepted declaration to the C++ kernel and to rulean with a set token and with a token that is not set.

### Fixed

- For an axiom, a definition, a theorem, an opaque constant and a mutual block, `Kernel::add_decl` now adds the `*Val` object of the declaration, as the C++ kernel does. Before, it wrote the constant again from the store, and the conversion into the store removes `mdata`, so the terms in the Lean environment had no `mdata`. The elaborator reads `mdata`, for example in the values of definitions.

## [0.0.13] - 2026-11-24

### Added

- The new module `rt` of `rulean-ffi` finds the functions of the Lean runtime when the program runs (spec 09.6.3). `Runtime::open` loads `libleanshared` of Lean v4.36.0 with `dlopen` and initializes the Lean modules one time in the process, and `Runtime::process` finds the functions in a Lean process. `dlopen` and `dlsym` are in the platform library, so the crate has no link-time dependency on Lean. `LeanMake` implements `Make` with the constructors that Lean exports, so Lean computes the cached data of each name, level and term. For other constructors it does what `lean_alloc_ctor` does, and the reference counts follow `lean_inc_ref` and `lean_dec_ref` of `lean.h`. The module is on Linux and macOS with 64-bit pointers.
- The CI job `ffi-runtime` runs the test `runtime` of `rulean-ffi` with the library of the Lean v4.36.0 release. The test writes each kind of term and constant with `LeanMake`, reads the objects back, gives terms to `Expr.dbgToString` and `Expr.equal` of Lean, checks the reference counts of shared terms, and frees a term of depth 100000. Without `RULEAN_LEAN_LIB`, the test uses the elan toolchain of v4.36.0 if it is there, and else it does nothing.
- `Encoder::declaration` of `rulean-ffi` writes a `Declaration` object for each kind of declaration (spec 09.6.3). An inductive block gives `inductDecl` with the types and their constructors in the order of `cidx`, and a quotient gives `quotDecl`.
- The dual-kernel test `dual` of `rulean-ffi` (spec 09.6.5). It gives each test declaration as one `Declaration` object to `lean_add_decl` of the C++ kernel of Lean v4.36.0 and to rulean, and requires the same verdict. The declarations are two inductive types, `Eq`, the quotient, definitions that need an iota step, an unsafe mutual block, and five declarations that both kernels must reject. Then the test reads 18 constants from the C++ environment and requires that they are the same as the constants of rulean. The CI job `ffi-runtime` runs it.
- The new module `kernel` of `rulean-ffi` has `Kernel::add_decl`, with the contract of `lean_add_decl` (spec 09.6.2). It checks a `Declaration` object against a Lean `Kernel.Environment` with rulean, and gives an `Except Kernel.Exception Kernel.Environment` object. It mirrors the transitive closure of the constants that the check can use with `lean_environment_find`, and adds the new constants with `lean_environment_add`. The kinds `unknownConstant`, `alreadyDeclared`, `thmTypeIsNotProp`, `excessiveMemory` and `deepRecursion` have the constructors of the C++ kernel, and the other kinds give `other` with a message. The mirror is made again for each call, and the heartbeat limit, the recursion limit and the cancel token have no effect yet. The test `dual` gives each declaration to `Kernel::add_decl` too, and compares the verdicts, the exception constructors and the constants of the result environments with the C++ kernel.

- The new feature `export` of `rulean-ffi` exports the symbol `lean_add_decl`, with the signature of the C++ kernel of Lean v4.36.0 (spec 09.6.2). The command `cargo rustc -p rulean-ffi --release --features export --crate-type staticlib` makes the static library that a build of Lean can link in place of the C++ kernel. Each thread gets its own `Kernel`, which finds the functions of the Lean runtime in the process. With the feature, the test `dual` gives each declaration to the symbol too and requires the result of `Kernel::add_decl`. The CI job `ffi-runtime` runs the test with the feature, makes the static library and checks that it exports `lean_add_decl`, and the job `clippy` checks the crate with the feature.

### Fixed

- The recursor that rulean makes for an inductive type now has the binder info of the C++ kernel. rulean does what `infer_implicit(rec_ty, true)` does in `inductive.cpp`, so the motive, the parameters and the indices are implicit in the usual case. Before, each binder had the default binder info. The four quotient constants now have the binder names and the binder info of `quot.cpp`. Before, the binders had no names and the default binder info. The checks compare these types up to α-equivalence, so no verdict changes, but in the in-process mode the elaborator reads the binder info (spec 06.6 and 09.6). The dual-kernel test found the two differences.

## [0.0.12] - 2026-11-24

### Added

- The CI job `proof-kernels` exports the proof package `RuleanProof` and its imports with lean4export, and requires that rulean, nanoda and con-leche accept the export (spec 10.9 and rule 5 of the release gate in 11.7). nanoda is built from the commit that the Lean Kernel Arena pins. con-leche is the package that `proof/` requires, and it runs in verified mode. The new script `scripts/proof-kernels.sh` does the export and the three checks.
- The release workflow builds each target on two runners. The second runner uses a checkout at a different path. The job `verify` compares the SHA-256 hashes of the two binaries, and the release is not published if they are different (spec 12.6). The compiler replaces the checkout path and the Cargo home with fixed names, and on Windows the linker writes no time stamp and no full PDB path. A pull request that changes the build runs the two builds and the comparison, but makes no release.
- The semantics profile `v4.37` for Lean v4.37.0-rc1 and the later 4.37 releases (spec 05.2). It has the rules of lean4#15103 (proof irrelevance before `whnf_core`), lean4#15371 (no `whnf` of a major premise that is a proof, and structure eta of the major premise when the recursor can eliminate into `Type`) and lean4#15373 (eta of a partial constructor application). The flags of lean4#16279 and lean4#16512 do not change rulean, because rulean rejects these inputs in each profile. lean4#15372 was reverted before v4.37.0-rc1, so unit-like eta does not change. `rulean --version` lists `v4.35, v4.37`. On the 30 Arena "either" tests, the `v4.37` profile accepts `eta-ctor`, `eta-struct-major-and` and the two `no-whnf` tests, and rejects `subject-reduction-redex`, with engine R and with engine F. The `v4.35` verdicts do not change.
- `docs/arena/either-v4.37.tsv` pins the verdicts of the 30 Arena "either" tests for the `v4.37` profile. The new script `scripts/arena-official.sh` runs `leanchecker --from-export` of a Lean release on each test and compares its verdict with a pinned file. The CI job `arena-either` runs it with v4.37.0-rc1, then runs `scripts/arena-check.sh` and `scripts/arena-confirm.sh` with `ARENA_PROFILE=v4.37`. These scripts and `scripts/arena-run.sh` read the profile from `ARENA_PROFILE`, and the default is `v4.35`.
- The new fault `FDefer` of engine F. Under `v4.37`, engine F gives a recursor step with a major premise that can be a proof to engine R. Engine F removes the fault, so it is never a verdict.
- The crate `rulean-ffi` reads Lean objects with the layout of the Lean runtime of v4.36.0 and converts a `Declaration` object into the store (spec 09.6.3 and appendix D). `heap` has the object model and a safe heap for tests, `live` reads the memory of the process and has the only `unsafe` block of the crate, and `conv` converts the seven constructors of `Declaration`. A free variable or a metavariable gives a fault of its own kind. The exported symbols are not done yet.
- `rulean-ffi` converts `ConstantInfo` objects into constants of the checker environment, and the new module `mirror` adds a list of these constants to a checker without a check (spec 09.6.3). The add is all or nothing. After the add, the checker compares the primitive targets with their references, as it does after a declaration. `Converter` keeps its tables of shared objects between the conversions of one call.
- The new module `make` of `rulean-ffi` writes the terms of the store and the constants of the checker as Lean objects (spec 09.6.3). The trait `Make` has the constructors of the Lean types, and each constructor consumes its object arguments, as the Lean functions do. `OwnedHeap` implements it. `Encoder` writes names, levels, expressions and `ConstantInfo` objects with an explicit stack, and a term that occurs two times is one object. A free variable of the store gives a fault.

### Changed

- The CI job `olean-xval` now fully checks Init and Std of v4.37.0-rc1 with the `v4.37` profile, and does not set `NO_PROFILE` for this release.
- The checker has the new flag `kernel_api` for a `Declaration` of the Lean API. With this flag, an inductive block is not compared with an export, and a `quotDecl` adds the four constants of `Quot` once and then does nothing, as the official kernel does. The flag is off by default, so the other readers do not change.

## [0.0.11] - 2026-11-24

### Added

- `proof/RuleanProof/Contracts.lean` states the island contracts K3 to K6 of spec 10.7, each with one theorem: `Frozen` for the frozen tier, `ScanAgrees` for the SIMD scanner, `NoWrap` for overflow and `AllOrNothing` for allocation failure.
- `cargo xtask profile` checks the build profiles of K5 and K6: `panic = "abort"` and `overflow-checks = true` in the release and dev profiles, and no global allocator in `crates/`. `cargo xtask all` runs it, so the CI job `policy` runs it too.
- `DEVIATIONS.md` gives the deviation register of spec 05.12 with the state and the tests of each row, and a note on each row. The README links to it.
- `SOUNDNESS.md` tells what the theorems T1 to T6 say and what they do not say, gives the state of each part of the proof, gives the trusted base table of spec 10.8 with the state of each mitigation, lists the island contracts K1 to K6, and has the history of soundness bugs. No soundness bug is known in a release.

### Changed

- In the deviation register (spec 05.12 and `docs/deviations.json`), D3 and D5 are now in place. The CI job `arena-either` checks the pinned verdicts of D3. For D5, the `.olean` reader already ignores the cached data, and the register now names the input error (exit code 4) for an `.olean` file with a structure that is not valid, and not a decline with the code `malformed-olean`. The code did not change.
- Engine F compares two values by their form before each step of `conv` and before lazy delta unfolds both sides (row O7 of spec 05.7.3). Engine R gets this for free, because the store shares equal terms, but engine F makes a new value at each evaluation. Before, lazy delta unfolded both sides of two equal applications of an abbreviation. On `Lean.Grind.Linarith.lt_norm`, engine F did 6,022 delta steps against 55 for engine R. The check visits at most 64 nodes. On the Init export of v4.36.0, engine F uses 431 G instructions, against 543 G before. On the 42 Arena perf tests, the verdicts do not change, and engine F uses 1138.5 G instructions, against 1148.7 G before. The new twin lemmas `same_true` and `lazyDelta_same` are in `proof/RuleanProof/Twin/Order.lean`.
- Engine F does not make a new store node for each constant that it evaluates. `eval` gives the constant node that it reads to the delta test. On the Init export of v4.36.0, engine F uses 709 G instructions, against 787 G before. The verdicts and the counts of the report do not change on the Arena tests.
- Engine F reads back fewer values for proof irrelevance. If the type of a constant ends in a bound variable whose type is a sort that is never zero, for example `γ : outParam (Type w)` in `HAdd.hAdd`, an application of the constant is never a proof, and the step does not read the two values back. On the Init export of v4.36.0, the read-backs of two glued values go from 3.03 M to 0.52 M, and engine F uses 607 G instructions, against 709 G before.
- Engine F does not stop at an answer of its inference that is in the confirm set of spec 05.1. Engine R confirms only that query on the read-back terms, and engine F then continues. Before, engine F stopped, and engine R checked the full declaration again. On the Init export of v4.36.0, engine F stops on 1,885 of 115,872 values, against 11,775 before, and it uses 543 G instructions, against 607 G before. On the 42 Arena perf tests, the verdicts do not change, and engine F uses 1149.5 G instructions, against 1151.7 G before.
- In the Lean statements of `proof/`, the contracts K1 and K2 are not free propositions now. `Interface` has the models `runAll` of `rulean-pool` and `readInput` of `rulean-io`, and `Interface.K1` and `Interface.K2` use the statements `ParallelAll` and `ReadsAs` of `Contracts.lean` on them. The new theorem `Interface.runAll_eq` shows that under K1 the result of the pool does not depend on the thread count or the schedule.

## [0.0.10] - 2026-11-23

### Added

- The weekly workflow `corpus` has the full suite of spec 08.7.2. After `rulean check`, it runs the official kernel `leanchecker --from-export` on the same export, and `scripts/corpus-gate.sh` checks that both accept, that the ratio of the CPU times is at least 10 (P1.a on Mathlib, P1.c on CSLib and Cedar), and that the peak memory of rulean is at most 4 GiB (P1.f). The runner has no hardware counters, so the ratio of CPU times is not the Arena measure.
- The manual workflow `profile` can profile one Arena test, for example `perf/magma-list-deep-n21`, with engine R or engine F (spec 08.7.3). `scripts/profile.sh` takes the name of the test and the directory of `scripts/arena-fetch.sh` in `ARENA_DIR`, and `ENGINE` selects the engine.

### Fixed

- Engine F lost the rules of a step that a cache saved, so an answer could be outside the confirm set of spec 05.1 when it must be in it. The slot of a glued value and the cache of `force` live across the queries of a declaration. A slot hit did not record a delta step, and a hit in the cache of `force` did not record a type-directed rule of the saved steps. Now a slot hit sets `F_DELTA`, and the cache of `force` keeps the rules of its steps and sets them again on a hit. Two new tests in `crates/rulean-core/tests/inductive.rs` check a declaration where each case occurs, and engine F accepted the value of each with no confirm before the fix. On the Arena tests, the verdicts and the counts of the report do not change, and the perf tests use 156.4 G instructions with engine F, against 158.7 G before.

## [0.0.9] - 2026-11-23

### Added

- The manual workflow `profile` gives an instruction profile of `rulean check` on Init, `Init.Prelude` or Std of Lean v4.36.0 (spec 08.7.3). `scripts/profile.sh` exports the module with leanexport and runs the check under callgrind or cachegrind, and the artifact has the cost of each function.

### Changed

- The `Nat` operations of the checker use fewer instructions on large values (spec 04.2.3 and 04.6). The hash of a large literal has four lanes that the processor runs at the same time. The schoolbook multiplication has the shorter operand in the outer loop, and the addition, the subtraction and the bitwise operations have no test of the length in their loops. A binary operation reads its arguments in the store and does not copy them. On `perf/gf3-matrix-product`, `rulean check` used 46.3 G instructions and now uses 28.7 G. On the Init export of v4.36.0, it used 229.3 G and now uses 225.3 G. The verdicts and the counts of the report do not change.
- A slot of the hash table of the store is one record with the hash, the handle and the epoch, and an entry of a memo map of the checker is one record with the keys and the value (spec 04.2.4). Before, each field was in its own array, so one step of a walk read up to six cache lines. On the Init export of v4.36.0, `rulean check` used 236.3 G instructions and now uses 226.5 G, and the peak memory went from 471 MB to 424 MB. The verdict and the counts of the report do not change.
- When two modules declare the same constant and neither constant subsumes the other, the error of `rulean olean` now gives the kind of each constant, the module of the first constant and the first reason that the test of the import of Lean fails, for example that the types are not the same. The weekly corpus run found such a clash on Mathlib, and the old text did not give enough data to find the cause.
- A manual run of the workflow `corpus` can skip the step check with the input `steps` set to `olean` (spec 11.2).

### Fixed

- `rulean olean` rejected Mathlib with `UnknownConst` on the copy `List.rec._@.Mathlib.Util.CompileInductive...` of `compile_inductive`. The fix for the `all` list in 0.0.8 gave such a copy to the checker as a single definition, but Mathlib adds the copies through `mutualDefnDecl`, and the value of a copy refers to the copy. Now the reader puts the copies with the same `all` list, safety and level parameters into one `Mutual` declaration (spec 07.3.4). The weekly corpus run found this on Mathlib (run 45180275749).
- The CI job `arena` failed on each push to `main` from 0.0.8. `scripts/arena-threads.sh` compared the counts `steps` and `interns` of the summary between one thread and four threads, but these counts depend on the job split, because each worker has its own store and caches. The script now does not compare them, and spec 08.3.4 gives the exception. The verdicts did not change.
- The `.olean` reader compares the types of two constants with the same name by the `==` of `Expr` in Lean, which ignores the binder names and the binder info (spec 07.3). Before, it compared the handles, so the step olean of the corpus run of Mathlib failed on the instance `CategoryTheory.Abelian.instIsStableUnderCobaseChangeMonomorphisms`, which two modules declare.

## [0.0.8] - 2026-11-23

### Added

- The work gate of the quick suite (spec 08.7.4). The JSON report has two new counts in `summary`: `steps`, the calls of `enter` of the type checker, and `interns`, the calls of `intern_expr` of the store. A sequential run gives the same counts on each machine. `rulean-bench work` compares the counts of reports with the baseline file `docs/bench/work.json` and fails on a change above 1% in either direction. `scripts/work-gate.sh` runs the gate on Init and Std of a Lean release, and the CI job `lake comparator` runs the script.
- The weekly workflow `corpus` runs rulean on the tests Mathlib, CSLib and Cedar of the Lean Kernel Arena, with one job for each test (spec 11.2). Each job makes the export again from the project at the commit of the Arena test, runs `rulean check` on the export and `rulean olean` on the oleans, and cross-validates the `.olean` reader with lean4export (spec 07.3.6). `scripts/corpus.sh` has the steps of the job, and the job records the time and the peak memory of each step. The Arena test Navier-Stokes uses Lean 4.34.0-rc2, so it is not in the run. A manual run can select one test with the input `test`.

### Changed

- The NDJSON parse uses fewer instructions. On the Init export of v4.36.0, `rulean check --parse-only` used 54.3 G instructions and now uses 28.5 G, and the full `rulean check` used 258.7 G and now uses 234.2 G. The digest, the counts and the verdict do not change. There are four changes. The key table of a JSON object is a fixed array and not a `Vec`, and the caller gives it, so an object needs no allocation and no copy. The scanner keeps one buffer for the fields of an object. The CLI gives a line to the parser from the read buffer when the line is fully in it, and it puts each new read buffer into the SHA-256 digest in one call, not one line at a time. The search for the newline and the UTF-8 check read 8 bytes at a time.
- The SHA-256 digest of the input uses the SHA instructions of the CPU if it has them: SHA-NI on x86_64 and SHA2 on aarch64 (spec 12.4). The new module `sha` of `rulean-io` finds them at run time, and without them it uses the portable code of `rulean_core::sha256`. `rulean check`, `rulean pack` and `rulean olean` use it. The portable code took about 51 instructions for each byte, and rulean reads each input two times. On the Init export of v4.36.0, `rulean check` used 298.9 G instructions and now uses 260.8 G, and the parse alone used 74.6 G and now uses 54.8 G. The digest does not change. `rulean version` gives the code that it uses in the new line `sha256`.
- The worker of `rulean-pool` takes its counter through the trait `Counter`, as in the Verus model of K1. The new test `each_claim_order_runs_each_job_once` checks each order of the claims of at most 3 workers on at most 5 jobs: each job runs exactly once and each worker stops (spec 10.7.1). The subset lint (rule S5) now also rejects `OnceLock`, `LazyCell`, `LazyLock` and each `Atomic` type in the core crates. Spec 10.7.1 gives the discharge of K3, by the type system and this lint, and of K4, which holds because rulean has no SIMD scanner.
- The weekly fuzz run has 2 shards of each target, and each shard runs 4 hours with 4 workers. This is 96 CPU-hours each week, and before it was about 1 CPU-hour (spec 11.5). The corpus of each shard is in the Actions cache, so the corpus grows from week to week.
- The memory budget of `--max-memory` now includes the buffers and tables of the readers (spec 05.11.1). The CLI checks the line buffer of an NDJSON input and the buffer of a binary input, the NDJSON parser checks its index tables and its list of declarations, and the olean reader checks the parts of a module and the tables of its decoder. Before, one short NDJSON line with a large index made the parser allocate up to 1 GiB for each table, and the budget did not see it. Now such an input gives exit code 3 (resource) under a small budget. During the check, the list of declarations counts in the measure of the checker.
- `scripts/olean-xval.sh` cross-validates the `.olean` reader on a list of modules, Init and Std by default (spec 07.3.6). The new CI job `olean-xval` runs it on Lean v4.35.0, v4.36.0 and v4.37.0-rc1, so each profile except `master` and each olean version of these releases is in the check. The `lake comparator` job does not run it any more. Locally, Init and Std of v4.35.0 and of v4.36.0 give no difference.

### Fixed

- `rulean olean` declined Mathlib as malformed, because the reader required that each unsafe or partial definition is in its own `all` list. The `compile_inductive` command of Mathlib adds a copy of a definition with a new name, and the copy keeps the `all` list of the original. The official kernel accepts such a `defnDecl`. Now the reader gives such a definition to the checker as a single definition, and `add_definition` checks it as the official kernel does (spec 07.3.4). The weekly corpus run found this on `Mathlib/Util/CompileInductive.olean.private`.
- The CI job `olean cross-validation (v4.37.0-rc1)` failed since it was added, because rulean has no profile for v4.37.0-rc1 yet and declined the export. The job now sets `NO_PROFILE=1` for this release. `scripts/olean-xval.sh` then requires that `rulean check` declines the export with `unsupported-version` and the exit code 2, and that `rulean olean --parse-only` loads the oleans. The comparison of the `.olean` reader with lean4export is the same as for the other releases (spec 07.3.6).
- `rulean help` did not list the options `--threads`, `--axioms` and `--session` of `rulean check`. Now it lists them, and a test requires that the help text has each option of `check`. `--help` or `-h` after a command, for example `rulean check --help`, now prints the help text with exit code 0. Before, it was an unknown option with exit code 64 (usage).
- `fuzz/Cargo.lock` had the version 0.0.5 of the rulean crates, so `cargo test --locked` in `fuzz/` failed, and the runs of the workflow `fuzz` since v0.0.6 failed. The lock file now has the version 0.0.7. The CI job `policy` checks that the lock file is up to date.

## [0.0.7] - 2026-11-23

### Added

- Engine F does the type check and the value check of a declaration with type inference on values (spec 05.4.5). The contexts are nodes of a tree with hash-consing, so a binder or a `let` with the same domain or value in the same context is one node, and the types and values of terms are cached for each node. A literal, a projection and a free variable go to engine R inference. If an equality check gives "not equal" or an answer in the confirm set, or if engine F stops with a fault, engine R does the full check of the declaration. So a reject always comes from engine R. With `--confirm all`, engine R checks each declaration again after engine F accepts it. The JSON report has the new counts `f_infer` and `f_infer_ok`, and `r_disagree` also counts the checks that engine F accepted and engine R rejected. Row O6 of the reordering table of spec 05.7.3 has no lemma yet, so engine R stays the default engine.
- With `--engine F`, the Arena test `perf/app-lam` used 50 G instructions and now uses 0.55 G, `perf/beta-ladder` used 12.8 G and now uses 0.21 G, and `perf/let-ladder` used 6.6 G and now uses 0.20 G. On the Init export (58,547 declarations), engine F used 974.0 G instructions and now uses 833.1 G, and engine F inference accepts 104,103 of its 115,869 checks. Engine R uses about 266 G on this export, so it is still much faster. All 225 Arena tests give the expected verdict with engine F and with engine R.
- `--max-memory <size>|none` and `--timeout <time>` for `rulean check` and `rulean olean` (spec 05.11.1). The default memory limit is 0.8 times the physical memory on Linux and macOS. The store checks the budget when an array of expressions or the literal array must grow, and the checker compares its memory with the budget before each declaration and at intervals inside a declaration. Above the budget, or at the deadline of `--timeout`, the result is exit code 3 (resource) and no verdict. The parser tables and the olean reader buffers are not in the measure yet.

## [0.0.6] - 2026-11-23

### Added

- `scripts/olean-xval.sh` cross-validates the `.olean` reader with lean4export on Init of a Lean release (spec 07.3.6). It requires that `rulean check` accepts the NDJSON export, that `rulean olean` accepts the oleans, and that the example `olean_compare` finds each declaration of the export in the oleans with the same content. The `lake` job of CI runs it on Init of v4.36.0. Locally, the script takes about 170 s.
- The `wide` feature of `rulean-cli` and `rulean-store` gives 64-bit expression handles for a corpus with more than 2^27 nodes of one kind (spec 04.2.1). Build it with `cargo build --release --features wide`. `rulean version` now gives the width of the handles. On Init of v4.36.0, the `wide` build of `rulean olean` uses 3.5% more instructions and 27% more memory, and it gives the same verdict. The CI job `wide` runs clippy and the tests on this build.
- The Verus proof of contract K1 for `rulean-pool` is in `proof/verus/pool.rs`. It is a model of `run_all`, and it shows that if `run_all` returns, the value at each job index `k` is the result of job `k`, for each schedule of the threads. The CI job `verus` runs it with Verus 0.2026.11.22. `proof/RuleanProof/Contracts.lean` states K1 as `ParallelAll`.
- `rulean olean [--path DIR]... MODULE...` loads the modules and their import closure from `.olean` files and checks them with engine R (spec 07.3). It takes the options of `rulean check`. Without `--path`, the search path comes from `LEAN_PATH`. A malformed file or a missing module gives exit code 4, an unsupported file gives 2. After the run, the command reads the files again and compares the SHA-256 digest, as `rulean check` does (contract K2).
- `rulean-olean` is the hardened reader. It reads format version 2 with the GMP number encoding, which Lean v4.33 to v4.36 write. It reads the three parts of a module of the module system, checks each object header and each pointer, decodes with an explicit stack, and orders the declarations so that each comes after the declarations that it uses. The native number encoding is a decline.
- On Init of Lean v4.36.0 (668 modules, 2004 files, 10.6 M objects), the reader gives 64,709 declarations in 4 to 5 s, and engine R accepts all of them. Init of v4.35.0 is also accepted. The example `olean_compare` compares the reader with lean4export: each of the 58,547 declarations of the NDJSON export of Init is equal to the declaration from the oleans, modulo binder names and binder information. When two modules have the same auxiliary theorem, the loader keeps the last copy, as the import of Lean does. The `lake` job of CI runs this comparison (see `scripts/olean-xval.sh`).
- The `.olean` reader reads format versions 3 and 4 without closures. Lean v4.37.0-rc1 writes version 4 for all modules. A file with closures is a decline, because the kernel input has none. In version 4, the reader checks the constant trie of each module, because the import of Lean finds the imported constants in this trie: the trie must map each name to the same constant as `constants`, each cached key hash must be the hash that Lean computes, and the children must be sorted by this hash (spec 07.3.3). On Init of v4.37.0-rc1 (678 modules, 2034 files, 11.5 M objects), the reader gives 67,961 declarations in about 6 s. Lean v4.37.0-rc1 has no semantics profile yet, so `rulean olean` declines it without `--profile`. With `--profile v4.35`, engine R accepts all declarations.
- `tests/fixture.rs` also decodes the files of `Init.Control.Do` of v4.37.0-rc1, and it has two tests that change the constant trie: a module without a trie and a wrong cached hash must give a malformed input.
- `Decl::Mutual` is a block of unsafe or partial definitions, as `mutualDefnDecl` of Lean. The checker adds it with `add_mutual`. The `.olean` reader makes it for each unsafe or partial definition, because a recursive partial definition refers to its `_unsafe_rec` constants. The `.rlb` format has the declaration tag 7 for it.
- `rulean-bench gate` checks limits on each result of a run file: `--correct`, `--max-virtual-seconds`, `--max-rss-mib` and `--max-wall`, with `--filter` to select the tests. It exits with code 1 if a limit fails or if no test matches.
- The workflow `nightly` runs rulean on the Arena tests each night with the cachegrind counter, prints the ratios to the official kernel as a trend, and checks two gates: correct verdicts with at most 4 GiB of peak memory, and no `perf/` test above 1 virtual second (P1.d). At this time the P1.d gate fails: 16 of the 42 `perf/` tests take more than 2 s, and `perf/magma-list-deep-n36` takes 243.7 G instructions.
- `tests/fixture.rs` of `rulean-olean` decodes the real files of `Init.Control.Do` of v4.36.0. It also decodes cut copies, which must give an error, and 1500 copies with changed bytes, which must give an error or a result and never a panic.
- `rulean_olean::decode_parts` decodes the three parts of one module from bytes in memory, with the same checks as the load from files. The fuzz target `olean` uses it.
- The directory `fuzz/` has three `cargo fuzz` targets of spec 11.5.1: `olean` (the parts of one module), `ndjson` (the NDJSON scanner and parser) and `rlb` (the `.rlb` decoder). The binary `seeds` makes the first corpus from the test files. The workflow `fuzz` runs each target for 60 s on a pull request that changes the readers, and for 20 minutes each week.
- `tests/fuzz.rs` of `rulean-format` decodes each find of the fuzzer in `tests/fuzz/`, and each find must give an error.
- The JSON report has the field `slowest`, with the 10 slowest declarations of a sequential run and the wall time of each in microseconds. The schema in `docs/report.schema.json` has the field.

### Fixed

- The `.rlb` decoder could allocate a very large vector after an earlier error in the same file, because the count of a list was not checked after the error. A count after an error is now zero, and the limbs of a number have the same check. The fuzz target `rlb` found this with a file of 3805 bytes that asked for about 6 GB.

### Changed

- The `olean` command was a decline before this change. All commands of spec 09.2 are now written.

## [0.0.5] - 2026-11-22

### Added

- `rulean-io` is the island of contract K2 (spec 10.7). It opens the input read-only and reads it in blocks of 1 MiB. `rulean check`, `rulean pack` and `rulean explain` read the input through it. After the run, `rulean check` and `rulean pack` read the file again and compare the SHA-256 digests. If the file changed, `rulean check` gives exit code 4 and no verdict, and `rulean pack` writes no file. The second read costs 1.5 s and 29 G instructions on the 584 MB export of Std, about 7% of the check. Standard input and a pipe cannot be read again, so the check does not apply to them.
- `proof/RuleanProof/Contracts.lean` states contract K2 as `ReadsAs`. The field `K2` of `Interface` is still a free proposition.
- `rulean check --threads N` checks the declarations with the two-stage scheduler of spec 08.3. The add stage runs in input order on one thread. It adds each axiom, definition, theorem and opaque constant with a check of the name only, and it checks each inductive and quotient declaration fully. The check stage puts the other checks into 256 jobs of consecutive declarations with about the same cost, and runs them on N threads. Each check sees only the constants before its declaration. The verdict, the rejected declaration, the quarantine and the axioms are the same as with one thread on all 225 Arena tests, and `scripts/arena-threads.sh` compares them in the `arena` CI job. Each worker keeps its session from one job to the next. On Std with four threads, the check stage had 3.9 jobs running at a time on average, and the run took 462.7 G instructions, against 449.2 G with one thread. The wall time went from 133.5 s to 35.7 s, but the test machine had other load during these runs, so the wall times are not exact. Each worker has a copy of the store, so the peak memory goes from 880 MB to 3285 MB. The default is one thread, which is the sequential check.
- `rulean-pool` has `run_all`, which runs each job one time on a set of scoped threads and puts each result in the slot of its job (contract K1), and `largest_first`, the order of jobs with the largest cost first. The Verus proof of K1 is not done yet.

## [0.0.4] - 2026-11-22

### Added

- `rulean check` checks an export with engine R. It reads the export, selects the semantics profile from the `lean.version` field of the meta line or from `--profile`, and checks the declarations in input order. It stops at the first declaration that is not accepted. The exit code follows spec 09.3: 0 for accept, 1 for reject, 2 for decline, 3 for a resource limit and 4 for a malformed input. An export from a Lean version with no profile declines with `unsupported-version`.
- `rulean check --report FILE` writes the JSON report of spec 09.4, and `--format json` writes the report to standard output. The report has the SHA-256 of the input, the profile, the verdict, the counts, the deviations, the quarantine array of spec 05.10 and the pin mismatch array. The schema is in `docs/report.schema.json`.
- `rulean check --trust-primitives-by-name` keeps the literal extensions on when a pin digest is not equal to its reference.
- `rulean-core` has the semantics profiles of spec 05.2. This version has only the `v4.35` profile, for Lean v4.35.0, v4.36.0 and the v4.36.x releases. `rulean version` lists the profiles.
- `rulean-format` has `parse_export`, which gives the declarations and the `lean.version` and `format.version` fields of the meta line.
- `scripts/arena-run.sh` is the entry of rulean in the Lean Kernel Arena. It runs `rulean check --profile v4.35` and maps the exit codes of spec 09.3 to the three Arena codes. `docs/arena/rulean.yaml` is the draft of the Arena entry.
- `scripts/arena-check.sh` runs the Arena entry on every Arena test and compares each verdict with the expected verdict. `docs/arena/either-v4.35.tsv` pins the verdict of each "either" test for the `v4.35` profile to the verdict of the official kernel v4.35.0. The `arena` CI job runs the script. All 225 tests of the Arena tarball give the expected verdict.
- `scripts/arena-build.py` builds the exports of the Arena tests that are not in the Arena tarball, with lake and the `leanexport` binary of the Lean toolchain. It keeps only the exports with the hash of the results. The new `arena either` CI job builds the 30 "either" tests with the Lean v4.36.0 release and checks the verdicts. `scripts/arena-check.sh` reads the `either/` directory and does not run the 2 tests on which the official kernel timed out. The other 28 tests give the pinned verdict.
- `rulean-format` has `Stream`, a parse that takes the export one line at a time. `parse_export` uses it.
- `rulean-core` has `sha256::Hasher`, a SHA-256 digest that takes its input in parts.
- `rulean-core` has the value arena of engine F (spec 04.5), in the module `value`. It holds values, closures, environments, spines and unfolding slots in typed arrays with `u32` handles. Environments and spines are persistent lists, so a push copies nothing. `reset` clears the arena at the end of a declaration. Engine F does not use it yet.
- `rulean-core` has `eval`, `apply`, `force` and `quote` of engine F (spec 05.4.2 and 05.4.3), in the module `nbe`. `eval` does beta and zeta and makes a glued value for each definition. `force` gives the weak head normal form of a value: the `Nat` extension, delta, iota, the quotient rules and the projections. It unfolds a glued value once and keeps the result in its slot. K-like reduction and structure eta read the major premise back and use engine R. `quote` reads a glued value back in folded form. The checker does not use engine F yet.
- The checker error `ArenaFull` is a resource failure, with exit code 3.
- `rulean-core` has definitional equality of engine F on values (spec 05.4.4), in the module `conv`. It uses the quick checks, beta, delta, iota, the `Nat` extension, proof irrelevance, lazy delta on folded definitions, the same head with equal arguments and function eta. It keeps the pairs of values that are not equal for the current query, and does not compare them again. Proof irrelevance does not read a value back if the head of the value shows that the value is not a proof. Engine F answers a query first. An "equal" answer is final, except in the confirm set of spec 05.1, where engine R confirms it. A "not equal" answer, or a fault of engine F, makes engine R decide the query.
- The value arena of engine F has a limit of 2^22 nodes in each array, about 0.2 GiB (spec 04.9). At the limit, engine R decides each query of the rest of the declaration. On the Arena test `ite-taken-branch-bad`, engine F took more than 90 s and 3.2 GB before this limit, and now it takes the same time as engine R.
- `rulean check --engine F|R` selects the engine, and `--confirm default|all` selects the queries where engine R confirms engine F. In this version the default is `--engine R`, because engine F is new. The JSON report has the new `engine` object with the counts of engine F.
- `scripts/arena-confirm.sh` runs engine F with `--confirm all` on each Arena test and fails if engine R does not confirm an equality of engine F. The `arena` and `arena either` CI jobs run it.
- `rulean diff INPUT --against CMD` checks an export with rulean and with another checker, and compares the two verdicts (spec 11.3). It reads the exit codes of the other checker as the Arena does. It exits with 0 if the verdicts are the same and with 1 if they are different. It takes the check options, such as `--engine`. It does not yet compare the verdict of each declaration.
- `rulean explain INPUT DECL` checks an export up to the declaration DECL and prints the rule trace of DECL (spec 09.2). Each line is one rule that the checker applied: delta, iota, the quotient rules, the `Nat` extension, proof irrelevance, function eta, structure eta, the unit-like rule, the string literal rule, and the answers of engine F. The indent shows the depth of the checker, and the last lines give the count of each rule. The trace keeps at most 100000 events. It takes `--profile`, `--engine` and `--confirm`.
- The proof package has the reordering lemmas O1 to O5 of spec 05.7.3, in `Twin/Order.lean` and `Twin/Zeta.lean`. A twin of the conversion loop has the quick check, the head reduction without delta, lazy delta with heights, a cache of equal pairs and the congruence of applications. The main theorem, `convF_conv`, says that each answer of the order of engine F is also an answer of the official order with some fuel. `convF_agrees` says that if both orders give an answer, the answers are equal. `zeta_lazy` says that a lazy `let` gives the value of the official substitution for a closed value. The twin terms have no binders and no types, and the link to the Aeneas model of engine F is not done yet.
- `rulean check --axioms LIST` gives the axioms that a theorem can use (spec 09.2). LIST is `any`, `none`, or names and `std` with a comma between them, and `std` means `propext`, `Quot.sound` and `Classical.choice`. The default is `any`. If every declaration is accepted but a theorem uses an axiom outside the list, the verdict is `axiom-policy` with exit code 5. `rulean check --format text --axioms std` is the command for an external kernel of `lake comparator`, and lake adds the path of the export at the end (spec 09.5).
- `tests/lake` is a small Lean project, and `scripts/lake-comparator.sh` runs `lake comparator` on it with rulean as an external kernel. The script also requires exit code 5 from `--axioms std` on a theorem that uses `sorry`. The new `lake comparator` CI job runs the script with the `bwrap` sandbox of lake and the Lean v4.36.0 release.
- `rulean-core` has the module `axioms`. It computes the axioms of each constant as `#print axioms` does: an axiom gives itself, a definition or a theorem gives the axioms of the constants in its type and its value, and an inductive type also gives the axioms of its constructors. The members of an inductive group share their axioms. The JSON report has the new field `summary.axioms_used`, with the axioms that the accepted theorems use.
- The checker keeps a session: the results of `infer` in infer-only mode, `whnf_core`, `whnf`, the definitional equality successes and the unfoldings of constants with level arguments, on frozen terms without free variables, stay from one declaration to the next (spec 08.4). The entries of a declaration go into the session only if the declaration is accepted. A result in the scratch tier is first copied into the frozen tier, with at most 10% of the scratch nodes of the declaration. Each entry has the length of the environment as its stamp. The session has at most 128 MiB, with a CLOCK policy in buckets of 4 entries. The session is not used with `rulean explain` and with `--confirm all`. `rulean check --session off` turns it off. The JSON report has the new `session` object with its counts. On the Init export of the Arena (58547 declarations), engine R used 306.5 G instructions and now uses 266.3 G, and the parse is 72.5 G of this. On the std export, engine R used 494.0 G and now uses 437.1 G, and the peak memory went from 971 MB to 1108 MB.
- `rulean pack INPUT -o OUT.rlb` writes the binary format of spec 07.2 from an NDJSON export, and `rulean check` reads a `.rlb` file. It finds the format from the first 8 bytes of the input. The decoder is in `rulean-format`, in the module `rlb`. It reads the tables in one forward pass, checks each index, each pad and the CRC-32C of each section, and makes each node again with the constructors of the store. The encoder is in `rulean-pack`. The JSON report gives the format `rlb-1` for a binary input. On Init, the file has 85 MB and the NDJSON export has 348 MB, and the parse takes 9.8 G instructions and not 72.6 G. On Std, the file has 140 MB and not 584 MB, and the parse takes 17.0 G and not 121.3 G. A full check of Std from the `.rlb` file takes 334 G instructions and 49 s, and from the NDJSON export it takes 439 G instructions and 67 s. The decode takes about 115 instructions for each byte, so the target of 3 instructions for each byte in spec 07.2.3 is not met.

### Changed

- Engine F does not run on a query whose success is already in the success cache of the declaration or in the session. On the Init export, engine F with `--session off` used 1026.1 G instructions and now uses 977.6 G. With the session, it uses 950.6 G. Engine R is still much faster on this export, at 266.3 G, so engine R stays the default.
- Proof irrelevance in engine F does not read back a value whose head is a local of a type that is not a proposition, for example `f : α → α` with `α : Type`. On the Arena test `church-numerals`, engine F used 251.09 G instructions and now uses 0.05 G.
- Engine F keeps the result of the `Nat` extension in the unfolding slot of the glued value, so the next `force` of the value does not compute it again. On the Arena test `gf3-matrix-product`, engine F used 148.94 G instructions and now uses 109.55 G.
- Engine F keeps the pairs of values that it found equal for the current query, and does not compare them again (row O2 of spec 05.7.3). On the Arena test `repeated-subproblem`, engine F used 3.71 G instructions and now uses 0.02 G.
- Engine F keeps the result of `force` of a glued value or of a neutral application of a constant for the current declaration. A recursor application has no unfolding slot, so before this change each `force` of the same value did the iota steps again. On the Arena test `gf3-matrix-product`, engine F used 109.55 G instructions and now uses 67.57 G.
- The value arena of engine F has a limit of 2^18 nodes in each array, about 25 MiB. Before this change the limit was 2^22. When engine F fills the arena, engine R does the work again, so a smaller limit wastes less work. On the 42 Arena perf tests, engine F used 1537 G instructions in total and now uses 1326 G. Engine R alone uses 1142 G. On `grind-ring-5`, engine F used 121.19 G and now uses 27.89 G. 21 tests still use more than 6 G. Engine R alone uses more than 6 G on 19 of them and does not finish in 60 s on 1 of them (`magma-list-pair-n21`).
- `scripts/arena-build.py` builds the Arena tests with a `url` field, such as Mathlib. It fetches the pinned commit of the repository, runs the `pre-build` commands with bash, and exports the module with the `leanexport` binary of the toolchain of the repository. It reads the test files with PyYAML if it is installed. With `--check RULEAN`, it sends each export to `rulean check -` through a pipe and does not write the export to the disk. The con-leche test is accepted in this mode.
- Engine R checks axioms, definitions, theorems and opaque constants in the scratch tier of spec 04.8. The terms that the checker makes for one declaration go into a separate node array, and the checker clears that array after the declaration. Inductive and quotient declarations use the frozen tier. On the full Init prelude, the check now takes 54 s and 964 MB, and before this change it took 93 s and 3.45 GB. On Std, it now takes 60 s and 1.6 GB, and before this change it took 192 s and 4.55 GB.
- `rulean check` reads the export one line at a time, and computes the SHA-256 digest of the input at the same time. The input is not in memory as a whole, so the peak memory of a check is less by the size of the export. A check of standard input with `-` works the same way.
- `rulean check` without `--parse-only` checks the export with engine R. Before this change, it declined.
- The `arena parse` CI job is now the `arena` job. It also checks the verdicts of the Arena tests.

## [0.0.3] - 2026-11-22

### Added

- `rulean-nat` has the `Nat` type of spec 04.6 with the 15 kernel operations, `log2` and decimal conversion. Multiplication uses Karatsuba from 32 limbs, and division uses algorithm D of Knuth. The tests compare each operation with `num-bigint`.
- `rulean-store` has the term store of spec 04: `u32` handles with the kind in the handle, one node array for each kind, side records with the hash, the loose bound variable range and the flags, and hash-consing with an open-addressing table. It also interns strings, names, levels, level lists and natural number literals.
- `rulean-format` has the lean4export NDJSON 3.x parser of spec 07.1. It is a hand-written scanner that writes into the term store and returns the declaration stream of spec 04.7. It checks the input rules of 07.1.2: index tables with a defined bit, no duplicate keys or indices, strict integers, UTF-8 and surrogate pairs, `natVal` form and bound, and `mdata` stripping. All 225 Arena tests parse.
- `rulean-core` has the universe level functions of spec 05.6, as a transcription of `level.cpp` of the official kernel v4.35.0: `mk_max` and `mk_imax` with their simplifications, `normalize` with a cache for each level handle, `is_equivalent`, `is_geq`, `normalizes_to_zero`, `instantiate` and the name order of the kernel.
- `rulean-core` has the expression operations of engine R, as a transcription of `instantiate.cpp`, `abstract.cpp`, `expr.cpp` and `expr_eq_fn.cpp` of the official kernel v4.35.0: `instantiate`, `instantiate_rev`, `abstract_fvars`, `lift_loose_bvars`, `lower_loose_bvars`, `has_loose_bvar`, `instantiate_lparams`, the application spine functions, `head_beta`, `cheap_beta_reduce` and `expr_equal`. Each operation has a cache keyed by the node and the binder offset.
- `scripts/arena-fetch.sh` downloads the Arena tests and results and keeps only the tests whose export has the hash of the results.
- The `bench` workflow runs the official kernel of Lean v4.35.0 on the Arena tests each week and compares its instruction counts with the Arena numbers.
- `docs/bench/baseline.md` records the first baseline run. The verdicts match the Arena on all 225 tests. The cachegrind counts are not within 2% of the Arena counts, so the 2% limit applies only to `perf`.
- `rulean-core` has the environment and the type checker of engine R, as a transcription of `type_checker.cpp`, `inductive_reduce_rec` and `quot_reduce_rec` of the official kernel v4.35.0. The checker infers types in the infer-only mode and in the check mode, reduces terms to weak head normal form in the official order (beta, zeta, projections, recursors, quotients, the `Nat` extension and delta), and decides definitional equality with lazy delta reduction, eta, structure eta, proof irrelevance, unit-like types and the `Nat` and `String` literal extensions. An error is a sticky fault, and a depth bound stops deep recursion. The `Nat` operations check the size bound of 128 MiB.
- `rulean-core` has the declaration checks of spec 05.9 and 06.5, as a transcription of `environment.cpp` and `quot.cpp` of the official kernel v4.35.0: axioms, definitions, theorems, opaque constants, mutual blocks of unsafe or partial definitions and the quotient constants. An unsafe definition may refer to itself, and a safe declaration may not refer to an unsafe or partial constant. The first quotient declaration adds the four reference constants. Each exported quotient declaration must be equal to its reference constant. A rejected declaration does not change the environment.
- `rulean check --parse-only` parses an export into the term store and prints the counts, the store memory and the time. Without `--parse-only`, `check` still declines until M2. A parse reject exits with code 4, and a decline exits with code 2.
- `scripts/arena-parse.sh` runs `rulean check --parse-only` on every Arena test, and the new `arena parse` CI job runs it on the downloaded Arena.
- `rulean-core` has the inductive checks of spec 06.2, as a transcription of `add_inductive` in `inductive.cpp` of the official kernel v4.35.0: the type and constructor checks, the uniform parameter occurrences, strict positivity, the universe bound of the fields, the elimination level, the K flag and the recursor rules. The checker makes the recursors and compares the types, constructors and recursors of the export with its own declarations.
- `rulean-core` has the nested inductive types of spec 06.3, as a transcription of `elim_nested_inductive_fn` and `restore_nested` in `inductive.cpp` of the official kernel v4.35.0. The checker replaces each nested occurrence with an auxiliary type, checks the larger mutual block, and then restores the nested occurrences in the types, constructors and recursors. The export must have the auxiliary recursors with the names `I.rec_1`, `I.rec_2` and so on. All 225 Arena tests give the expected verdict, and the full Init prelude is accepted.
- `rulean-core` has the primitive pinning of spec 05.8. When the export declares a `Nat` operation, `Nat`, `String`, `String.ofList`, `Char`, `Char.ofNat`, `List` or `eagerReduce`, the checker compares the SHA-256 digest of the declaration with the digest of the reference declaration of the `v4.35` profile. If the digests are not equal, the extension of that name is off, and the constant unfolds like any other definition. This is deviation D1. `Checker::trust_primitives` keeps the extensions on, as the official kernel does. The `Checker::pin_mismatch` list gives the names that are not equal to their reference.
- `scripts/pin-digests.py` computes the reference digests from lean4export files. The `arena parse` CI job checks that the digests in `pin_ref_v4_35.in` are the digests of the Lean v4.36.0 exports of the Arena, and that engine R accepts the full Init prelude with no pin mismatch.
- `docs/deviations.json` is the deviation register of spec 05.12.

### Changed

- The store hash of a `lam`, `pi` or `let` node does not mix the binder name or the binder info. This is the method of Lean. Alpha-equivalent terms now have equal hashes, so `expr_equal` can use the hash to reject unequal terms.

### Fixed

- The `extract` job failed on `rulean-nat`, because Aeneas binds its `Fuel` type to the Lean name `Nat`. The type now has the Lean name `BigNat` in the extracted code. The Rust name does not change.
- `cargo xtask all` runs the subset check too. Before this change, the `policy` CI job did not check the Aeneas subset.

## [0.0.2] - 2026-11-21

### Added

- `flake.nix` pins Aeneas, Charon and the Rust nightly of Charon with one Aeneas commit.
- `scripts/extract.sh` translates the four crates of the verified core to Lean with Charon and Aeneas, and the `extract` CI job runs it on each PR.
- The Lean proof package in `proof/`, with con-leche pinned by commit. The `proof` CI job builds it, checks it with the official kernel and audits its axioms.
- `scripts/proof-rules.sh` checks the source rules of spec 10.9 on the Lean files.
- A draft of `proof/RuleanProof/Statements.lean` with the theorems T1 to T6 of spec 10.1, stated over an interface of the objects that later milestones add.
- `scripts/leanchecker.sh` checks the proof package and all of its imports with the official kernel.
- `rulean-bench run` runs a checker on each test of a corpus and records the instructions, the wall time, the CPU time and the peak memory in the format of the Arena. It counts instructions with `perf`, valgrind cachegrind or the macOS `time -l`.
- `rulean-bench compare` compares the instruction counts of two runs, or of a run and the Arena `results.json`.

### Changed

- The `extract` CI job keeps the Nix store in the Actions cache, so it does not build the Aeneas tools again on each run.

## [0.0.1] - 2026-11-21

### Added

- The `rulean` command line with `help` and `version`. The other commands of the spec exit with code 2 and name the milestone that adds them.
- The exit codes of spec section 09.3.
- CI on Linux (x86-64 and ARM), macOS and Windows, CodeQL, OpenSSF Scorecard, zizmor and Dependabot.
- A release workflow that builds the binaries, writes SHA-256 checksums and signs build provenance attestations.
- The specification in `docs/spec/`.
- The crates of spec section 03.3 as empty libraries. The four crates of the verified core are `no_std`.
- `cargo xtask deps`, which checks the dependency rule of spec section 03.3, and the `policy` CI job that runs it.
- `cargo xtask nonc`, which checks the no-C policy of spec section 13.3: no banned crate and no `links` key in the dependency graph, and no C, C++, assembly or prebuilt native file in the tree or in the vendored source of any dependency.
- `deny.toml` and a `cargo-deny` CI job for advisories, licences, sources and banned crates.
- `cargo xtask subset` checks that the core crates stay in the Aeneas subset of spec 10.6. `cargo xtask all` runs it.
- The core crates declare `#![forbid(unsafe_code)]`.

[Unreleased]: https://github.com/tamnd/rulean/compare/v0.11.2...HEAD
[0.11.2]: https://github.com/tamnd/rulean/compare/v0.11.1...v0.11.2
[0.11.1]: https://github.com/tamnd/rulean/compare/v0.11.0...v0.11.1
[0.11.0]: https://github.com/tamnd/rulean/compare/v0.10.0...v0.11.0
[0.10.0]: https://github.com/tamnd/rulean/compare/v0.9.1...v0.10.0
[0.9.1]: https://github.com/tamnd/rulean/compare/v0.9.0...v0.9.1
[0.9.0]: https://github.com/tamnd/rulean/compare/v0.8.16...v0.9.0
[0.8.16]: https://github.com/tamnd/rulean/compare/v0.8.15...v0.8.16
[0.8.15]: https://github.com/tamnd/rulean/compare/v0.8.14...v0.8.15
[0.8.14]: https://github.com/tamnd/rulean/compare/v0.8.13...v0.8.14
[0.8.13]: https://github.com/tamnd/rulean/compare/v0.8.12...v0.8.13
[0.8.12]: https://github.com/tamnd/rulean/compare/v0.8.11...v0.8.12
[0.8.11]: https://github.com/tamnd/rulean/compare/v0.8.10...v0.8.11
[0.8.10]: https://github.com/tamnd/rulean/compare/v0.8.9...v0.8.10
[0.8.9]: https://github.com/tamnd/rulean/compare/v0.8.8...v0.8.9
[0.8.8]: https://github.com/tamnd/rulean/compare/v0.8.7...v0.8.8
[0.8.7]: https://github.com/tamnd/rulean/compare/v0.8.6...v0.8.7
[0.8.6]: https://github.com/tamnd/rulean/compare/v0.8.5...v0.8.6
[0.8.5]: https://github.com/tamnd/rulean/compare/v0.8.4...v0.8.5
[0.8.4]: https://github.com/tamnd/rulean/compare/v0.8.3...v0.8.4
[0.8.3]: https://github.com/tamnd/rulean/compare/v0.8.2...v0.8.3
[0.8.2]: https://github.com/tamnd/rulean/compare/v0.8.1...v0.8.2
[0.8.1]: https://github.com/tamnd/rulean/compare/v0.8.0...v0.8.1
[0.8.0]: https://github.com/tamnd/rulean/compare/v0.0.19...v0.8.0
[0.0.19]: https://github.com/tamnd/rulean/compare/v0.0.18...v0.0.19
[0.0.18]: https://github.com/tamnd/rulean/compare/v0.0.17...v0.0.18
[0.0.17]: https://github.com/tamnd/rulean/compare/v0.0.16...v0.0.17
[0.0.16]: https://github.com/tamnd/rulean/compare/v0.0.15...v0.0.16
[0.0.15]: https://github.com/tamnd/rulean/compare/v0.0.14...v0.0.15
[0.0.14]: https://github.com/tamnd/rulean/compare/v0.0.13...v0.0.14
[0.0.13]: https://github.com/tamnd/rulean/compare/v0.0.12...v0.0.13
[0.0.12]: https://github.com/tamnd/rulean/compare/v0.0.11...v0.0.12
[0.0.11]: https://github.com/tamnd/rulean/compare/v0.0.10...v0.0.11
[0.0.10]: https://github.com/tamnd/rulean/compare/v0.0.9...v0.0.10
[0.0.9]: https://github.com/tamnd/rulean/compare/v0.0.8...v0.0.9
[0.0.8]: https://github.com/tamnd/rulean/compare/v0.0.7...v0.0.8
[0.0.7]: https://github.com/tamnd/rulean/compare/v0.0.6...v0.0.7
[0.0.6]: https://github.com/tamnd/rulean/compare/v0.0.5...v0.0.6
[0.0.5]: https://github.com/tamnd/rulean/compare/v0.0.4...v0.0.5
[0.0.4]: https://github.com/tamnd/rulean/compare/v0.0.3...v0.0.4
[0.0.3]: https://github.com/tamnd/rulean/compare/v0.0.2...v0.0.3
[0.0.2]: https://github.com/tamnd/rulean/compare/v0.0.1...v0.0.2
[0.0.1]: https://github.com/tamnd/rulean/releases/tag/v0.0.1
