# 19. Engine V: values from the start to the end of a check

This section gives the design of engine V, a new engine that checks a declaration with values only. It follows from the gap of section 18. The design takes the parts that the fastest rivals share, and it puts them in the core crates of rulean, inside the Aeneas subset.

## 19.1 Why a new engine

Section 18 gives three facts.

1. rulean uses 81.0 G on `init`, and the target is 23.7 G. nano-lean and gruszka use about 25 G.
2. The value core of nano-lean uses 25.4 G on `init`, and its term core uses 140.2 G, with the same parse and the same session. So the method of the check gives a factor of 5.5.
3. Engine R uses about 72 G after the parse. Sections 12.8 and 12.9 show that the construction of terms is about half of the check, and that no single change of engine R removes more than about 18% of its interns.

Engine F does not close the gap either. Engine F makes values, but each value is new, a closure keeps all of its environment, and engine R does the inference and most of the queries (12.2, 12.8). Section 12.8 shows that one part of the rival design alone (shared spines and environments) makes engine F slower. The parts work only together: shared values are useful only if the environments are pruned, and the memos are useful only if the values are shared.

So engine V is a new engine with all the parts from the start. It does not replace engine R. Engine R stays the reference engine, and it checks each declaration that engine V does not accept.

## 19.2 The principles

Each principle is in nano-lean (5cd4a25, `src/value_checker`) or in gruszka (edd7d47), or in both.

| Number | Principle | nano-lean | gruszka |
|---|---|---|---|
| V-a | The check makes no terms. The inference returns values. A read-back to a term is not necessary. | yes | yes |
| V-b | Each value is hash-consed when it is made. The hash uses the handles of the children, so it is O(1). Two equal values have the same handle. | yes | yes |
| V-c | A closure keeps only the entries of its environment that its body reads. An entry that the body does not read is a hole. | yes, a 32-bit mask | yes, a mask |
| V-d | Each value has memo slots for its weak head normal form, its form without delta, its unfolding and its type. | yes | yes |
| V-e | `eval` has a memo at the key (term, environment, level substitution). | yes | no |
| V-f | The value of the body of a definition is made once for each (constant, levels). The right side of a recursor rule is made once for each (recursor, rule, levels). | yes | yes |
| V-g | The locals of binders are canonical for each (depth, domain). So a value under a binder is the same value in each declaration that makes it, and the memos are valid across declarations. | yes | yes |
| V-h | A session keeps the values and the memos across declarations. It is reset when it is larger than a limit. | 64 MiB | 8 MiB |
| V-i | The equality has a cache with the two results. Before a full comparison of two applications of the same head, a probe with a budget compares the arguments. | yes, 16384 and 1024 steps | yes, 256 steps, last argument first |
| V-j | The type of a lambda is a pi type with a typed closure. The application of a typed closure to a value infers the type of the body under that value. So the inference never abstracts a local. | yes | no |

## 19.3 The values

The values are in one arena for each worker. A handle is a `u32` index. The arena has no Rust closures, no `dyn`, no `Rc` and no `Cell`, so it is in the subset (spec 10.6). Each value has one record with the node, the four memo slots (`whnf_core`, `whnf`, the type and the forced value) and the open flag. Thus a read of a node and its memo touches one cache line, and not seven side arrays.

| Kind | Fields |
|---|---|
| `Sort` | a level |
| `Pi` | the domain value, a closure |
| `Lam` | the domain value, a closure |
| `Neu` | a head, a spine |
| `Nat` | a small number in the node, or the handle of a large number |
| `Str` | the handle of a string |
| `Hole` | none. It is the value of an entry that no body reads. A read of a hole is a fault of engine V, and engine V then declines the declaration. |

A head is a local, a constant with its levels, or a stuck projection.

| Head | Fields |
|---|---|
| `Local` | the depth, the type value, and for a `let` the value |
| `Const` | the name, the level list |
| `Proj` | the structure name, the field index, the value of the structure |

A closure is the tuple (body term, environment, level substitution, typed). A spine is a hash-consed list of argument values. An environment is a hash-consed list of values, where bound variable 0 is the head of the list.

An environment of at most 64 entries is one run of an array, so a read is one index. A larger environment is a chain of frames of 64 entries, and the entries above the last full frame are nodes with links. The form depends only on the length, so two environments with the same entries have the same handle. A push makes at most one frame of 64 entries, and a read follows at most 63 links and then one link for each frame. Before this change, each push copied the full environment. A chain of `n` binders then cost `n^2` copies, and on the perf tests `beta-ladder`, `app-lam` and `let-ladder` engine V used 74.7 G, 38.6 G and 5.3 G instructions. With the frames, these tests use 4.8 G, 0.13 G and 0.07 G.

A level substitution has a handle. The handle 0 is the identity. `eval` of a `Sort` or a `Const` applies the substitution to the levels with a memo at (level, substitution), so the instantiation of the levels of a constant makes no term.

The hash-cons tables use `rulean_store::Table`. The hash of a node mixes the kind and the handles of its fields, so a hash costs a fixed number of instructions.

A neutral value is made in one step from a head, a spine prefix and the new arguments (`mk_neu`). The hash of the spine is computed from the prefix and the arguments, and the value table is probed with this hash. A spine node is made only on a miss. Before this change, each application to a neutral value made a spine node and then a value node, and most of the spine nodes were already in the table. On `init`, the instructions with `--engine V` decrease from 61.7 G to 60.3 G with this step, and to 58.1 G with the value records.

## 19.4 Evaluation

`eval(term, env, sub)` gives a value. It reads the memo at (term, env, sub) first, where `env` is the environment of the term pruned as in 19.5. The memo is a direct-mapped table that starts with 2^12 entries and grows to 2^22 entries when it fills (19.38), so it can lose an entry but it has no walk. A bound variable reads no memo, because the read of the environment is cheaper than the memo. A sort, a constant and a literal do not read the environment, so they use a second direct-mapped memo of 2^16 entries at the key (term, sub). On Init, 15.1 M of the 40 M atom evaluations are constants, and this memo decreases the time of engine V from 55.5 G to 52.6 G instructions.

| Term | Value |
|---|---|
| `BVar i` | entry `i` of `env` |
| `Sort l` | `Sort` of `l` under `sub` |
| `Const c ls` | `Neu(Const c (ls under sub), [])`. Delta is not done here. |
| `App f a` | `apply(eval f, eval a)`. If the head of `f` is a lambda whose body does not read its variable, the argument is a hole, and `a` is not evaluated. |
| `Lam` and `Pi` | the domain value and a closure. The environment of the closure is pruned (19.5). |
| `Let x t v b` | `eval b` with `eval v` at the head of `env`, or a hole if `b` does not read `x` |
| `Lit` | a `Nat` or a `Str` value |
| `Proj s i e` | the field `i` if `eval e` is an application of the constructor, or a stuck `Proj` head |

`apply(f, a)` on a lambda evaluates the body of the closure with `a` at the head of its environment. `apply` on a neutral value adds `a` to the spine. `apply` on another value gets the weak head normal form of `f` first.

An application with more than one argument to a lambda does all the beta steps in one step. If the body of the closure is a lambda term, and so on for `k` lambda terms, then `apply` takes `k` arguments together. It evaluates an argument only if the body of its lambda reads the variable, else the argument is a hole. It pushes the `k` values to the environment of the closure in one step (`push_env_many`, with the same hash as `k` single pushes) and it evaluates only the last body. Thus the `k - 1` lambda values between the steps are not made. On `init`, this change and the pi cursor of 19.6 decrease the evaluations from 19.1 M to 13.5 M and the instructions with `--engine V` from 70.1 G to 61.3 G.

## 19.5 Pruned environments

A closure keeps only the entries of its environment that its body reads. The mask of a term is the set of the loose bound variables of the term below 64, as a 64-bit word. A term with a loose bound variable at 64 or more keeps its full environment.

The mask is not stored in the expression store, because the frozen tier of Mathlib has 268 M nodes, and 8 more bytes for each node is about 2 GiB. Engine V keeps the masks of the terms that it reads in a direct-mapped table of the session at the key of the term. A miss computes the mask from the masks of the children, and each child mask goes into the table. So a shared subterm is read once, and the cost is linear in the size of the term as a graph. A walk of the term as a tree, with a budget, costs more than the memos save, because `eval` and `infer` get the mask of each term that they read. The recursion stops at a term whose loose range is 0 or 1, which the store already keeps for each node (`loose_range`).

The pruned environment has the same length as the loose range of the body. Each entry that the mask does not have is a hole. So the indices of the body do not change, and two closures that read the same values have the same environment handle.

The memo key of `eval` and `infer` also holds the pruned environment of the term, and not the full environment. A term that is reached under two contexts that differ only in entries that the term does not read then has one memo entry. Without this, the Arena test `fueled-chain` is exponential in engine V: a subterm with 2 free variables is inferred again under thousands of environments, and `chain12_datF` costs 1 s against 4 ms in engine F. A cut of only the entries after the loose range is not sufficient, because the entries that differ are also inside the loose range. The pruned environment of a pair (environment, mask) goes into a direct-mapped table, so a second prune of the same pair does not build the list again.

## 19.6 Inference

`infer(term, env, sub, depth)` gives the type of the term as a value. It has two modes, as the C++ kernel has. The check mode checks each part of the term. The infer mode only computes the type, and it uses the memo at (term, env, sub), with the pruned environment of 19.5.

| Term | Type |
|---|---|
| `BVar i` | the type of entry `i` |
| `Sort l` | `Sort (succ l)` under `sub` |
| `Const c ls` | the type of `c` evaluated with the substitution of `ls`. The check mode tests the count of levels. The value is made once for each (constant, levels). |
| `App f a1 ... an` | the type `t` of `f`. For each `ai`, the weak head normal form of `t` is a `Pi` with domain `A`. The check mode tests that the type of `ai` is equal to `A`. Then `t` is the closure applied to `eval ai`, or to a hole if the codomain does not read its variable. |
| `Lam x A b` | `Pi(eval A, typed closure of b)`. The check mode checks that `A` is a type, and it checks `b` with the canonical local of (depth, `eval A`). |
| `Pi x A b` | `Sort (imax s1 s2)`, where `s1` is the sort of `A` and `s2` is the sort of `b` under the canonical local |
| `Let x t v b` | the type of `b` with `eval v` at the head of `env`. The check mode tests that the type of `v` is equal to `eval t`. |
| `Lit` | the constant `Nat` or `String` |
| `Proj s i e` | the type of the field `i` of the constructor of `s`, with the parameters of the type of `e` and the projections of `e` before `i` |

The type of `App f a1 ... an` uses a pi cursor. When the codomain of a pi value is a pi term, the cursor keeps the term and the argument values that are not yet in an environment, and it goes to the next pi term without a value for the pi type between the arguments. The cursor evaluates a domain only in the check mode, where the domain is compared with the type of the argument. The domain is evaluated with the memo of `eval`, and not with the argument path, because the same domain is read again for each application of the same function. At the end, or at a codomain that is not a pi term, the cursor pushes the argument values in one step and evaluates the term. On `init`, the weak head normal form steps on the types of the arguments decrease from 2.96 M to 0.45 M.

The application of a typed closure to a value `w` gives the type of the body with `w` at the head of the environment, in the infer mode. In a comparison of two pi types, both sides get the same canonical local, so the infer memo finds the type that the check mode computed.

In the check mode, the type `tb` of the body of `Lam x A b` is a value. If `tb` has no local, it cannot have the local of `x`, so the codomain is the same value for each argument. Then the type is `Pi(eval A, c)`, where `c` is the closure of `#1` with the environment `[tb]`. The closure does not read its variable, so an application of the type gives `tb` with no new infer of `b`. Without this rule, a nest of N lambdas that are applied to arguments infers each body again for each application, which is O(N²). On the perf test `beta-ladder`, the count of infers decreases from 4.0 M to a small number, and the instructions decrease from 4.98 G to 0.09 G. On `init` and `std` the instructions decrease by 0.6%.

The type of a value (for proof irrelevance, structure eta and the unit-like rule) uses the memo slot of the value. A local has its type in the head. A constant has the type of 19.6. A spine applies the pi type of the head to the arguments.

## 19.7 Reduction

`whnf_core(v)` does beta, the projection of a constructor, the iota step of a recursor, the steps of `Quot.lift` and `Quot.ind`, and the unfold of a `let` local at the head. `whnf(v)` also does delta and the extensions of `Nat` and `String`. Each result goes into the memo slot of the value and of each value on the way.

- Delta: the unfolding of `Neu(Const c ls, args)` is `apply(body value of (c, ls), args)`. The body value is made once for each (constant, levels) in the session.
- Iota: the major premise gets its weak head normal form. If it is a constructor application, the right side of the rule is made once for each (recursor, rule, levels), and it is applied to the parameters, the motives, the minor premises and the fields. A `Nat` literal is a constructor application for this step. Structure eta for a recursor and the K rule are as in engine R.
- `Nat` and `String`: the binary operations of `Nat` on two literals use `rulean-nat`, with the same rules as engine R (spec 05.5). A `String` literal is a constructor application only where a step needs it.
- Large numbers: a result of a `Nat` operation with more than 2 limbs is a `Big(i)` value. The number is item `i` of a list of the arena, and it does not go into the store. Thus the store does not hash and keep each step of a long computation on large numbers. The arena list is cleared with the arena. Two literals compare their numbers, and a `Big` value has the type `Nat`. On the Arena test `perf/gf3-matrix-product`, this change decreases the time of engine V from 21.6 G to 18.0 G instructions, and engine F alone uses 18.7 G.
- The operations read the operands by handle (zero, a number of the store or a number of the arena), and they do not copy a number.
- Unfold memo: the result of one delta step on a neutral value goes into the memo slot of the value. A `Neu` value does not use the slot of `Susp` values, so the record does not get larger. On Init, the unfolds decrease from 1.90 M to 1.38 M.

The code is in `vwhnf.rs` and `vreduce.rs`. Iota, structure eta for a recursor, the K rule, the `Quot` steps and the `Nat` and `String` extensions are done. With these rules, engine V does not accept 103 of the 115872 checks of `init`, and the default engine checks these declarations again. Before the K rule, structure eta and the `String` rules, engine V did not accept 1301 checks.

## 19.8 Equality

`eq(a, b, depth)` gives true, false or unknown.

1. If `a` and `b` are the same handle, the result is true.
2. The cache of the session has the pair (smaller handle, larger handle) with the result true or false. A pair under a local is valid in each context, because the locals are canonical (19.9).
3. Both sides get `whnf_core`. Two sorts compare their levels. Two pi types or two lambdas compare the domains, and then the closures under the canonical local of (depth, domain).
4. Proof irrelevance: if the type of `a` is a proposition, the result is the equality of the types. Before the two type computations, a cheap test reads the form of the value and the declared types of the constants. A sort, a pi type, a literal, and an application of a constant whose type after the arguments is a sort that is not zero, are not proofs. Such a value skips this step.
5. Lazy delta: the side with the larger definitional height unfolds first, as in engine R. Before each unfold, the `Nat` extension is tried on each side, as in `lazy_delta_reduction` of engine R. If it gives a result, the equality of that result and the other side is the result. Without this step, `Nat.add` on two literals unfolds to `Nat.rec`, and iota makes a chain of `Nat.succ` as long as the literal.
6. Two applications of the same head compare their arguments before lazy delta, as in the official algorithm, and again after each unfold. An earlier version did the reverse for a regular definition (row O12 of spec 05.7.3): both sides unfolded first, so that `false && a` and `false && b` on the Arena test `perf/short-circuit-and` did not compare the open terms `a` and `b`. With the session caches of 19.9 the argument check of that test is cheap, and the test costs 0.02 G instructions in each order. On Init, the arguments first decrease the unfolds from 2.17 M to 1.90 M and the time of engine V from 57.2 G to 55.5 G instructions.
   If a side can unfold, the compare of the arguments is a guess, because lazy delta can still find the equality. So this compare has a bound of 16384 on the work count of 19.10 (`TRY_WORK`). When the compare uses the bound, it gives false, and the check goes on with lazy delta. On the Arena test `perf/short-circuit-and`, the compare of `eqA 600 x y` and `Nat.beq x y` in `false && _` is such a guess. Without the bound, that compare uses the full budget of the check, engine V declines, and the test costs 6.48 G instructions and not 1.23 G.
7. Offset: before each unfold, two sides of type `Nat` that are a literal or a chain of `Nat.succ` and `+ k` on a base compare as offsets, as in row O11 of spec 05.7.3 and `conv_offset` of engine F. The bases are the same and the offsets are equal, or the larger offset decreases to the smaller. A side unfolds at most 16 times to find its offset.
8. After lazy delta stops, a side gets only the steps of `is_def_eq_whnf` of engine R: the projection of a structure that reduces with delta, and the `Nat` extension if neither side has a local. If a side changes, the equality starts again at step 1. Before this rule, engine V did a full `whnf` here. On `Nat.succ (x + 32767)` with a local `x`, that full `whnf` makes a chain of `Nat.succ` as long as the literal, and the depth limit (19.10) then stops the check. On Init, this rule decreases the declined declarations from 103 to 27, and the instructions do not change.
9. Eta, structure eta, the unit-like rule and the `Nat` and `String` literal rules are as in engine R.

Each value, environment and spine records if it contains a local, as `has_fvar` of a term in engine R. The record is set when the arena makes the node, so a test costs one read.

Engine V does not reject a declaration. If the value check of engine V does not give true, engine R checks the declaration again, as it does after engine F today (`f_check_value`). So a gap or a bug in the completeness of engine V costs time, but it does not change a verdict. A bug in the soundness of engine V can change a verdict, so the tests of 19.12 run engine R after each accept of engine V.

## 19.9 The session

The arena, the tables and the memos are kept across declarations. A fact of engine V is a fact about values. A value mentions only constants of the environment, which only grows, and canonical locals, whose type is in the value. So a fact stays true in a later declaration, and no fact needs the stamp of a declaration. Level parameters are names, and a fact with a level parameter is true for each level, so it is also true in a later declaration with the same names.

The session is reset when the arena is larger than a limit. The first limit was 64 MiB, as in nano-lean (18.4 shows that nano-lean gains 10% with 4096 MiB). Each worker has its own session, so the threads share no mutable state. The table shows the cost of the limit `V_SESSION_BYTES` with `--engine V` and one thread. The limit of one check (`V_CHECK_BYTES`) is 1024 MiB in each row. The instructions are of one run, and the noise is about 3 G.

| Limit | Init | Init RSS | Std | Std RSS |
|---|---|---|---|---|
| 128 MiB | 56.1 G | 702 MB | 102.3 G | 857 MB |
| 256 MiB | 53.8 G | 927 MB | 99.8 G | 1128 MB |
| 512 MiB | 53.2 G | 1031 MB | 97.1 G | 1342 MB |
| 1024 MiB | 52.0 G | 1590 MB | 94.7 G | 1956 MB |

Each halving of the limit costs 1% to 3% more instructions and saves 15% to 30% of the RSS. The limit was 512 MiB. 19.37 makes the limit a part of the budget of `--max-memory`, from 512 MiB to 2048 MiB. The RSS of the same run changes by up to 0.5 GB on the test machine, so the RSS column shows a trend and not an exact cost.

A memo and a value of engine V keep the handles of terms. A handle of the frozen tier names the same term for all of the run. A handle of the scratch tier names a term only until the end of its declaration (spec 04.8). Engine V gets a scratch term only with the theorem tier (spec perf/20.5.1), because the tier reads the value of a theorem into the scratch tier just before its check. In v0.9.0, `clear_scratch` started the scratch indices again at 0, so the next declaration gave an old handle to a new term. A memo of engine V then found a fact about a different term. On the Arena files with `--theorem-tier on`, this caused an index panic in `v_eq`, and a wrong fact could also change a verdict. Now `clear_scratch` does not use a scratch handle again. The first scratch index of each kind moves past the nodes of the last declaration, and the read of a scratch node subtracts this offset. When the offset of a kind is more than half of the indices of the kind, all offsets start again at 0 and the count `scratch_gen` of the store changes. Engine V resets its session when this count changes, and the reset also removes the masks of scratch terms. The offset costs 0.2 G to 0.6 G more instructions on Init and Std (0.3% to 0.7%) with no tier, and the counts of the check do not change. The other method is that engine V declines a value in the scratch tier. With `--theorem-tier on`, this costs 87.6 G and not 60.8 G on Init, and 153.8 G and not 109.0 G on Std, so it is not used.

The memory of engine V counts in the budget of `--max-memory`. Engine V does not start a check when the budget does not have `V_SESSION_BYTES` free, and engine V releases all its memory when a check ends above the budget. Thus engine V never causes a memory limit error, and engine R checks the declaration in the memory that engine V released. With `--threads N`, each worker has a session, so the memory of engine V can be N times larger. The shared budget then stops engine V in the workers before the budget is full.

## 19.10 Limits

- A declaration has a budget of values. When engine V uses the budget, it declines, and engine R checks the declaration.
- Engine V counts heartbeats as engine R does, so that the rule of spec 09.6.4 can be measured. If engine V uses the heartbeats of the declaration, it declines.
- The depth of the recursion has two limits. The nesting of all calls has the limit 32768, so a chain of thousands of `let` or beta redexes is checked by engine V. The nesting of `whnf`, `whnf_core` and `eq` has the limit 2048. A unary recursion on a large literal nests these calls once for each unit of the literal, and with this limit such a check stops early. With the limit 32768 for all calls, the 27 checks of Init that engine V does not accept stop after about 490 K steps and not 31 K steps, and Init costs 10 G more instructions.
- A check has two bounds of work. The fuel (`V_FUEL`, 131072) bounds the unfolds. The work count (`V_WORK`, 2^26) bounds the calls of eval, infer and eq with their memo hits, and the unfolds. The bounded compare of 19.8 step 6 gives false and the check goes on, so without the work count a check can do work with no unfold and no limit. An earlier version of the bounded compare did not end in 300 s on the Arena test `perf/loop-unfolded-once`. On `init` and `std`, the largest work count of an accepted check is 0.41 M and 1.90 M, and no check stops on a bound.
- Inductive types, quotients and the checks of the names stay in engine R. They are a small part of the time [U for Mathlib].

## 19.11 The place in the code

Engine V is in `rulean-core`, in new modules: `vvalue.rs` (the arena, the tables and the memos), `veval.rs`, `vinfer.rs`, `vwhnf.rs`, `vdefeq.rs` and `vcheck.rs`. The checker gets one new field for the arena of engine V. `check_constant_val` and `check_value` call engine V first when the engine is V, in the same way as they call engine F inference today. The CLI gets `--engine V`. Since step V8, engine V is the first engine of the default `rulean check`, and engine F with engine F for conversion only checks each declaration that engine V declines. `--engine F` and `--engine R` run only that engine. `rulean explain` runs engine V only with `--engine V`, because its trace has the rules of engines R and F.

## 19.12 Tests

- Unit tests for each module, on small terms.
- The 225 Arena tests and the 28 exports of `allcheck` with `--engine V`. Each verdict must be the expected verdict.
- `--engine V --confirm all`: engine R checks each declaration that engine V accepts. The count of disagreements must be 0 on the Arena tests and on `init` and `std`.
- The report gives the counters of engine V: the declarations that it accepts and declines, the hits of each memo, the values, and the resets of the session.

## 19.13 Gates

Engine V becomes the default engine of `rulean check` only if all of these are true (measured with `scripts/rivals.sh` as in 18.1):

| Gate | Target |
|---|---|
| V-G1 | each Arena test gives the expected verdict, and `--confirm all` gives 0 disagreements |
| V-G2 | `init` with the default engine is faster than 81.0 G |
| V-G3 | the sum of the 44 perf tests is less than 199.0 G |
| V-G4 | `std` is faster than 144.3 G |

The goal of section 18.5 stays: at most 23.7 G on `init`, 36.4 G on `std` and 100.0 G on the perf set. The parse (8.7 G on `init`) must also go to at most 3 G for the goal on `init`, and that is a step after engine V.

The decision of step V8 used these values. The default engine is engine V first, with one thread. The perf set is the minimum of 3 runs interleaved with the old default engine, which costs 158.8 G on the same machine.

| Gate | Measured | Target | Result |
|---|---|---|---|
| V-G1 | 225 of 225 Arena tests. `--confirm all`: 0 disagreements on the Arena tests (26551 accepts), `init` (115841 accepts) and `std` (200082 accepts) | as in the gate | pass |
| V-G2 | 52.05 G | less than 81.0 G | pass |
| V-G3 | 112.6 G | less than 199.0 G | pass |
| V-G4 | 96.30 G | less than 144.3 G | pass |

Before the bounded compare of 19.8 step 6, the gates also passed (52.93 G, 140.8 G and 96.09 G), but some perf tests were much slower than with the old default engine, for example `perf/ite-taken-branch` at 8.63 G and not 1.19 G. That broke the rule of 19.14, so V8 waited for the bound. With the bound, the largest costs against the old default engine are 0.5 G on `perf/grind-ring-5` and 0.27 G on `perf/fueled-chain`, and about 0.04 G on very small tests for the tables of engine V. Step V7 looks at these costs.

## 19.14 The order of the work

| Step | Content | Measure |
|---|---|---|
| V1 | the arena of values, the hash-cons tables, the memo arrays, the level substitutions and the canonical locals, with unit tests | unit tests |
| V2 | `eval`, `apply`, the pruned environments and the eval memo | unit tests, values for each term |
| V3 | the inference in the two modes, with an equality that has only steps 1 to 3 of 19.8, behind `--engine V` | the share of the declarations of `init` that engine V accepts |
| V4 | `whnf_core` and `whnf`: delta, iota, projections, quotients, `Nat` and `String` | the share of accepts, the instructions on `init` |
| V5 | the full equality: the cache, proof irrelevance, lazy delta with the probe, eta, structure eta, the unit-like rule | the share of accepts, the perf set |
| V6 | the session across declarations and its limit | `init`, `std` and the perf set against the limit |
| V7 | the profile of `init` with engine V, and the changes that it shows | `init`, `std`, the perf set |
| V8 | the decision on the default engine with the gates of 19.13 | the gates |

Each step is a PR. A step that makes the default engine slower is not merged. Before V8, engine V ran only with `--engine V`, so the default verdicts and counts did not change. V8 makes engine V the first engine of the default `rulean check`. The work count of the report (spec 08.7.4) then includes the work count of engine V.

## 19.15 The profile of step V7

Step V7 measured `init` with engine V as the default engine (main at 6b37e94, one thread, `--report /dev/null`). The total is 52.5 G. The parse is 8.3 G, so the check is about 44 G. The report gives 42.0 M work counts of engine V (`VStats::work`), so the check uses about 1000 instructions for each work count.

### 19.15.1 The time of the check

The table gives the self time of the functions of the check thread, from `sample` at 1 ms.

| Function | Self time |
|---|---|
| `v_eval` (the eval memo, the last-result memo and their probes) | 12.3% |
| `mk_neu` (the hash, the probe and the spine copy of a neutral value) | 9.3% |
| `push_env` (the copy and the probe of a flat frame) | 9.0% |
| `v_infer` | 6.2% |
| `v_mask_at` and `v_agree` | 9.6% |
| `v_eval_node` and `mk` | 8.3% |
| `env_of`, `v_prune_at`, `push_env_many` and `flat_insert` | 7.1% |
| `Axioms::of_expr` (the axioms of the report) | 3.8% |

No function has more than 13%. The environments (push, prune, agree and the masks) together use about 26%.

The inclusive time gives the same result from the other side. `v_infer` holds 77% of the check thread. In `v_infer`, 45% is the compare of the type of each argument with the domain of the pi type (the check mode of 19.6), and 65% of that compare is `v_eval` under `v_eq`. The compare of the inferred type with the declared type at the end of a declaration is 3%.

### 19.15.2 The compares of the check mode

A count in a local build gives the result of each compare of the check mode on `init`:

| Result | Compares | Work |
|---|---|---|
| The same handle | 8332399 | 0.1% |
| A hit of the equality cache | 915382 | 5.6% |
| Equal by structure, before lazy delta | 649175 | 82.7% |
| Lazy delta, proof irrelevance, a projection or eta | 36166 | 11.5% |

Of all these compares, 207 give false, and engine V then declines. So 84% of the compares cost nothing, and the structural compares use most of the work. Of the structural compares, 378245 are two pi values and 236679 are two neutral values with the same head. The first argument that has a different handle is a suspended domain in 208320 compares, a neutral value with a different head in 139480, a typed closure in 125249 and a pi value with a different body term in 86660.

### 19.15.3 The designs that were measured

Each design was measured on `init` and `std` against main. None of them is faster, so none is merged.

| Design | `init` | `std` | Reason |
|---|---|---|---|
| main | 52.5 G | 95.6 G | |
| A push is one node, and a frame starts at each multiple of 8, 16 or 64 entries | 58.0 G to 59.9 G | 107.4 G to 108.2 G | A pruned environment of `n` entries makes `n` nodes, and a read walks the nodes. |
| A push is one node, and a pruned environment stays a flat frame | 57.9 G | 105.3 G | A read of bound variable `i` walks `i` nodes, and the reads of bound variables are more frequent than the pushes. |
| The domains of pi values, lambda values and `let` values are values, not `Susp` | 53.3 G | 94.9 G | The suspended domains go away, but the same compares then stop at a typed closure. The work count goes up by 3%. |
| Only the domains of pi values are values | 51.5 G | 94.7 G | `init` is 2% faster, but `std` changes less than 1%, and the perf set is 0.4 G slower. |

The flat frames of 19.5 stay. A push copies the frame, but a read of a bound variable is one load, and the reads are the more frequent operation.

### 19.15.4 What the profile shows

The profile shows no single hot spot. The rivals of 18.4 use the same method: hash-consed values, pruned environments with masks, memos keyed by the environment, and a session across declarations. nano-lean also has these parts, so the factor of about 2 against its value core is the cost of each operation, not the number of operations. The causes are the handles into arrays with a bounds check at each read, the overflow checks of the release profile, and the hash and the probe of each new value.

The goal of 18.5 stays open. The next steps go to the larger parts of the cost:

- The parse is 8.3 G of `init`, against 2.6 G for the import of nano-lean. The hash-cons of the export nodes (`mk_app_once` and `probe`) is 42% of the parse time.
- The axioms of the report walk each declaration again, and a shared subterm is walked once for each declaration.
- The structural compares of the check mode are 32% of the work of engine V. A compare that knows that the two values come from the same term in agreeing environments can stop early.

## 19.16 The long computations

Section 19.15 is about `init`, where most declarations are short. The perf set (spec 18.3) has a different profile: a small number of tests do a long computation, and these tests use most of the instructions. This section gives the measures of these tests after #326 and #329, and the designs that were measured for them.

### 19.16.1 The tests that use the most instructions

The table gives the instructions of one thread, the least of 3 runs, at main after #329.

| Test | rulean | nano-lean |
|---|---|---|
| `magma-list-deep-n36` | 27.37 G | 2.88 G |
| `short-circuit-and-bad` | 22.80 G | 1.18 G |
| `gf3-matrix-product` | 17.31 G | 7.62 G |
| `magma-list-pair-n21` | 10.06 G | 14.53 G |
| `grind-ring-5` | 5.79 G | 1.39 G |

The first three tests use 67.5 G of the 106.85 G of the perf set. The other tests are near nano-lean or faster. In each test of the table, engine V declines the main declaration at its work bound, and engine F does the check. In the magma tests, engine G computes the closed `decide`.

### 19.16.2 The final reject

A bad test fails at the final compare of the declaration. If engine V can give a sure false there, engine V can reject the declaration with no work of engine R. The design counts each step of the compare that is not sure (a work bound, a fuel stop, or a constant that stays folded because its value is not loaded), and it gives a reject only if no such step happened.

The measure is negative. With one pass, the reject never fires on the bad tests of the perf set, because each final compare stops at a bound. With a second pass that has no bound, the reject fires, but the bad tests use more instructions than engine R alone. A bad test of the perf set needs the full computation to give false, so a cheap sure false does not exist for it. The design is not merged.

The work found one rule that helps with no cost: row O8 of spec 05.7.3 (the taken branch) in the lazy delta of engine V (#329). `ite-taken-branch` goes from 1.08 G to 0.67 G, and `gf3-matrix-product` goes from 18.15 G to 17.31 G.

### 19.16.3 The cost of one step

The magma tests look up an entry of a `List Nat` with `List.get!Internal`, which is a structural recursion through `List.brecOn`. One step of the lookup is one iota step of `List.rec` and one of `Nat.rec`.

A count in a local build on `magma-list-deep-n21` gives these numbers.

| Engine | Lookups | List steps | Steps of the engine | Instructions for each list step |
|---|---|---|---|---|
| G (in the default check) | 1766 | 380204 | 12.3 M machine steps | about 7 k |
| V with no bound | 903 | 63105 | 1.87 M evals, 267 k unfolds | about 70 k |

Engine V does fewer lookups and fewer list steps, because its values are hash-consed: an equal operation is computed once. The low count of list steps for each lookup (70 against 215) shows that some `below` values of a suffix of the list are shared between lookups. But each eval of engine V uses about 2500 instructions. On this test, 52% of the evals are lambda terms (the alternatives of the matchers and the minor premises), and each one prunes its environment and hash-conses the closure. The self time of engine V on `magma-list-deep-n36` is about 30% in the hash-cons (`mk_neu`, `mk`, the table inserts) and about 36% in the environments (`push_env`, `push_env_many`, `env_of`, `v_prune_at`, `v_mask_at`, `v_agree`).

Engine G does each step with no hash and no prune, but it does no sharing across lookups, so it does 215 list steps for each lookup.

nano-lean has the same method as engine V (spec 18.4): pruned environments, hash-consed values and eager arguments of a neutral head. So the factor of about 10 on these tests is not a different algorithm. It is the cost of each eval, together with the number of evals.

### 19.16.4 The parse

The parse is the largest single part of `init` and `std` that engine V does not touch.

| Input | Parse only | Full check | Share |
|---|---|---|---|
| `init` | 8.39 G | about 48.5 G | 17% |
| `std` | 13.95 G | about 88.3 G | 16% |

The import of nano-lean uses 2.56 G on `init`. On `std`, the self time of the parse is about 40% in the JSON scan (`Parser::line`, `Cur::num`), about 35% in the hash-cons of the nodes (`mk_app_once`, `probe`, `intern_expr`, `push_node`) and about 11% in the SHA-256 of the input, on the hash thread. The export has one line for each node, and the store has the same count of nodes on `init` (6137092). So the probe of the parse finds no equal node, and it only puts each node into the table for the terms that the check makes later.

### 19.16.5 The next designs

These designs come from the measures above. None of them is measured yet.

1. A lambda value that an iota step or a beta step uses at once does not need a hash-cons and a pruned environment. Engine V can keep such a value as a plain closure with the environment of the eval, and hash-cons it only when a compare or a memo key needs its handle.
2. Engine G can keep the result of an iota step of a recursor on a closed major premise, so that the `below` values of a list are shared between lookups, as in engine V. Then engine G does the same count of list steps as engine V at about one tenth of the cost of each step.
3. The parse can put the nodes into the table in one pass after the last line, or only when the check makes its first term, because the probe of the parse finds no equal node.

Each design is a PR with the measures of the perf set, `init` and `std`. A design that does not make the default engine faster is not merged.

## 19.17 The peel of the value check

The value check of a declaration tests that the type of the value is equal to the declared type. Before this change, engine V inferred the type of the full value. For each lambda of the value, engine V checked the domain, inferred the body under a local and made a pi value. Then `v_eq` compared the pi value with the value of the declared type, one binder at a time, and each step evaluated the two bodies again under a new local.

The value of a definition or a theorem usually starts with a lambda for each pi of its type, and the domain of each lambda is often the same term as the domain of the pi. The type check of the declared type already checked these domains. nano-lean (spec 18.4) uses this in its value check, and engine V now does the same:

1. While the value is a lambda and the type is a pi, engine V takes both binders together. One local, with the lambda domain as its type, is the variable of both bodies.
2. If the lambda domain is not the same term as the pi domain, engine V checks that the lambda domain is a type, and keeps the two domains for step 4.
3. Engine V infers the type of the remaining body of the value, and evaluates the remaining body of the type in the same environment.
4. Each kept lambda domain must be equal to its pi domain, and the inferred type must be equal to the value of the body of the type.

A domain that is the same term is in the same context in the two terms, up to the earlier domains. Each earlier domain is the same term or is compared in step 4, so the check is the check of `infer` and `is_def_eq` on the full terms. Engine V never rejects (19.11), so a false result of a step gives the declaration to engine R and does not change a verdict.

| Run | Before | Peel |
|---|---|---|
| `init`, check | 48.69 G | 47.38 G |
| `std`, check | 88.50 G | 86.12 G |
| perf set, check | 106.85 G | 107.93 G |

The perf set does not change, except `gf3-matrix-product`, which moves by up to 1.7 G from run to run with the same binary (17.31 G, 18.17 G and 19.02 G before the change). The perf set has few lambdas at the top of a value, so the peel is a small part of it.

## 19.18 The study of the rivals and the build

After 19.17, `init` is still about 2 times the goal of 18.5. This section gives a second study of the source of nano-lean and gruszka (spec 18.4), and a measure on rulean for each difference that the study found. Each measure is on this machine with one thread, in one batch with main. The count of main moves by up to 5% from one batch to the next, because engine V reads the free memory of the machine for its budget (19.10). So only counts of the same batch are compared.

### 19.18.1 What the rivals do differently

| Part | nano-lean | gruszka | rulean |
|---|---|---|---|
| Import | No hash-cons. The export id of a node is its handle. | No hash-cons. A proof value stays as bytes until its check. | Each node is hash-consed. |
| Environment push | One node, and one probe of a table keyed on the value and the parent environment. A run of 64 nodes becomes one frame. | The run of the parent grows in place when the parent is the top of the run. | The flat frame of at most 64 entries is copied. |
| Build of the Arena entry | PGO trained on `init`, with `target-cpu=native` | PGO trained on `init`, with `target-cpu=native` | `cargo build --release`, no PGO |

The values, the pruned environments, the memos keyed on the environment and the session across declarations are the same method in the three checkers (19.15.4).

### 19.18.2 The measures

1. The environment push. A count in a local build on `init` gives 13.26 M pushes with a mean length of 4.7 entries (64% are hits), 1.41 M pushes of more than one value with a mean length of 5, 2.59 M pruned environments with a mean length of 8, 65.0 M reads with a mean index of 5, and 15 k builds above 64 entries. The environments are short, so the copies of the pushes cost at most about 1 G, which is about 2% of `init`. There are 5 reads for each push. This agrees with 19.15.3, where each design with a push of one node was slower. The push is not a cause of the gap.
2. The hash-cons of the import. In a local build, the parse makes each `app` node with no probe and no table entry. The parse of `init` goes from 7.35 G to 6.26 G, so the probe is 1.09 G (15% of the parse, about 2.4% of `init`). The check of `init` then fails with `ExportMismatch`, because the checks of an inductive block and `expr_equal` (spec perf/11.17) need one handle for two equal terms. The gain is small and each engine uses this property, so the hash-cons stays. In time, the probe is 43% of the parse, because each probe is a cache miss, but the Arena counts instructions.
3. The overflow checks. A build with no overflow checks gives 44.50 G on `init` and 81.91 G on `std`, against 44.88 G and 82.01 G for main. The difference is less than 1%, so the release profile keeps the checks.
4. `target-cpu=native`. With the same profile, `init` is 40.76 G with this flag and 40.58 G without it. The flag gives nothing on this machine, so rulean does not use it, and a release binary runs on each CPU of its target.
5. PGO. The table gives the count of each build.

| Build | `init` | `std` | perf set |
|---|---|---|---|
| main | 44.55 G | 82.06 G | 105.33 G |
| PGO, trained on `init` and the perf set | 39.87 G | 72.98 G | 92.72 G |
| PGO, trained on the Arena tarball | 40.86 G | 74.38 G | 92.84 G |

PGO gives 8% to 12% on each input, and each verdict stays the same. The Arena tarball does not have `init`, so its profile is about 1 G worse on `init`.

### 19.18.3 The inclusive profile

The self profile of 19.15.4 has no hot function. The inclusive profile of `init` at main counts each function once for each sample where the function is on the stack. The value check is 71%, `v_eval` is 38% and `v_eq` is 32%. Under `v_eq`, `v_eval` is 57%, `v_eq_binder` is 34% and `v_unfold` is 23%. So most of the cost of an equality is the evaluation of the two bodies of a binder under a new local, as in 19.15.2.

### 19.18.4 The decision

The study finds no single cause of the gap in the check. Each measured difference of the method is at most about 2.4% of `init`. The one large difference is the build: the Arena entries of both rivals use PGO, and the entry of rulean does not.

So rulean builds with PGO:

- `scripts/pgo-build.sh` builds an instrumented rulean, checks each export of the Arena tarball with `--profile v4.35 --threads 1`, merges the counts, and builds rulean again with the profile. The tarball is the download of `scripts/arena-fetch.sh`. A hosted copy of `init` would give about 1 G more on `init`, but it is one more file to keep, so it was not used then. Section 19.36 adds `init` to the training set on Linux, made from the official release of Lean.
- The Arena entry (`docs/arena/rulean.yaml`) builds with this script.
- The release workflow has a job that makes one profile for each target. The two builders of the target use that profile, so the job verify still compares two builds of the same input (spec 12.6). The profile is a release asset, so a person can build the same binary again.

PGO changes only the choices of the optimizer, such as the inlining and the order of the blocks. It does not change the meaning of the program, so the tests of the code are tests of the PGO binary. The release workflow runs the tests before the build with the profile.

The counts of the rivals in 18.4 are builds with no PGO. So PGO puts rulean on the same build as the rivals in the Arena, and it does not close the gap of 18.5 by itself.

## 19.19 The profile after PGO

This section gives a callgrind profile of `init` with the default engine order, and the three steps that came from it. The profile run uses `--report`, so it also checks the axioms with engine V (about 1.77 G). Under valgrind, the SHA-256 of the input reread is about 50% of the count, because the profile build does not use the SHA instructions of the CPU. Without it, the count is 47.45 G. The profile is flat, as in 19.15.4:

| Part | Count |
|---|---|
| The MurmurHash3 steps of `rulean_store::hash` | 5.01 G, of which about 4 G is in the tables of engine V and in the memos |
| The bounds checks of the slices | 3.86 G |
| The entry and the exit of `v_eval` and `v_eval_node` | about 1.3 G |

### 19.19.1 The theorem prop test

The value check of a theorem tests that its type is a proposition. `add_theorem` did this test with engine R, so the type of each theorem was inferred two times: once by engine V in the type check, and once by engine R. Now `v_check_type` keeps the level of the sort that it found, and the test reads this level when engine V accepted the type. With `--confirm all`, engine R also does the test, and a different answer counts as a disagreement. The change gives about 1 G less on `init` and on `std` (#340).

### 19.19.2 The declines of engine V

Engine V gives 28 declarations of `init` and 82 declarations of `std` to engine R. The cause of most of these declines is in `v_eq_core`. The first step compares the two sides as applications with a bound of 2^14 steps (`TRY_WORK`). If the bound stops the compare, the result is false. When neither side can unfold, for example two applications of `Eq`, the lazy delta loop has no step, and the false result goes to the end of `v_eq_core`. Engine R does the same compare with no bound.

A branch did the compare again after the delta loop when the bound had stopped it. The table gives the mean of two runs. Each batch has its own runs of main, and only the counts of one batch are compared.

| Batch | Build | `init` | `std` | Declines of `std` |
|---|---|---|---|---|
| 1 | main | 44.86 G | 82.32 G | 82 |
| 1 | Redo with no bound | 45.51 G | 83.33 G | 32 |
| 2 | main | 44.70 G | 82.03 G | 82 |
| 2 | Redo with a bound of 2^18 | 45.24 G | 82.53 G | |
| 2 | Redo with a bound of 2^16 | 44.87 G | 81.88 G | |

The redo removes 50 declines of `std`, but it gives no gain. On these declarations, engine V uses about the same count as engine R. Also 43 of the redos of `std` stop again at the budget of engine V, so their work is lost. So the declines are not a cause of the gap, and the branch is not merged.

### 19.19.3 The hash of the tables

A key of the caches of engine V (the slots of `veval`), of the value tables (`vvalue`) and of the pair memos (`memo`) is two to four handles. Each lookup compares the full key, so a collision costs one more probe and does not change a result. These tables do not need the full mix of the store hash, which uses two products for each word and a finish step of two more products.

The module `fxhash` gives a step with one product, as in the hash of `rustc` (FxHash): the state turns left by 5 bits, takes the exclusive or with the word, and is multiplied by an odd constant. The high bits of a product depend on each bit of the operands, so a slot that the high bits select reads the state with no finish step. The value tables and the memos use the store table, which selects a slot by the low bits, so they keep one finish step.

Two batches on this machine with one thread give these counts. In batch 2, the perf set is the least of three runs for each test.

| Batch | Build | `init` | `std` | perf set |
|---|---|---|---|---|
| 1 | main | 44.76 G | 81.95 G | |
| 1 | fxhash | 42.04 G | 77.34 G | |
| 1 | main | 44.77 G | 82.19 G | |
| 1 | fxhash | 42.38 G | 77.27 G | |
| 2 | main | 44.84 G | 82.52 G | 105.22 G |
| 2 | fxhash | 42.29 G | 77.49 G | 104.01 G |

The change gives about 6% on `init` and on `std`, and each verdict of the perf set stays the same. The Arena tests with `--confirm all` give 0 disagreements and the same 17 tests with exit code 2 as main. The store hash stays MurmurHash3 for the terms, because the hash of a term is part of its node (spec 04.2.3).

## 19.20 The root cause of the remaining gap

After 19.19, the PGO build uses about 37 G on `init` and about 68 G on `std`. The goals of 01 are 22.4 G and 34.6 G. This section finds where the remaining count goes. It compares the work of engine V with the work of the fastest rival, and it compares the cost of one unit of work.

The work of engine V is the sum of the counters `evals`, `eval_hits`, `infers`, `infer_hits`, `eqs`, `eq_hits` and `unfolds` of the report. On `init` the work is 38.48 M, and on `std` it is 67.73 M. So engine V uses about 1 000 instructions for each unit of work on the PGO build.

### 19.20.1 The equalities of the argument check

The check of an application compares the inferred type of each argument with the domain of the function type. A scratch build put each of these compares in one class, and it counted the work of the compare. The table gives `init`.

| Class | Compares | Work |
|---|---|---|
| The two values are the same handle | 8.26 M | 0 |
| The force step or the memo gives the result | 1.04 M | 1.02 M |
| The compare of the two sides as applications (`v_try_struct`) gives true | 562 K | 11.27 M |
| The lazy delta loop gives true | 16.6 K | 0.29 M |
| A step after the delta loop gives true | 19.2 K | 1.15 M |
| The result is false | 200 | 0.26 M |

The argument check uses 14.0 M of the 38.48 M units of `init`, and 80% of this work is in the compares that `v_try_struct` makes true. On `std`, these compares are 1.07 M, and their work is 21.4 M of 67.73 M. So about 30% of all the work of engine V is a structural walk over two values that are equal but that are not the same handle.

The next table gives the kind of the two values at the top of these compares, and the kind of the first two arguments that are not the same handle in the spine compare at the outer level.

| Kind | Top of `init` | Top of `std` | First argument of `init` | First argument of `std` |
|---|---|---|---|---|
| Pi and Pi | 310 684 | 612 853 | 56 429 | 83 902 |
| Neutral and neutral | 250 752 | 458 687 | 199 765 | 357 440 |
| Lambda and lambda | 0 | 0 | 29 174 | 101 470 |
| Sort and sort | 749 | 1 924 | 0 | 0 |

No compare has a suspended value at these places. The values are equal, but the closures in them are not the same handle. A Pi value or a lambda value keeps a body term and an environment. Two closures of the same function can have a different body term, for example the body of the domain of a lambda that infer gives (19.6), or a different environment that holds the same values. The eval cache of `veval` shares a value only when the environment handle, the substitution and the term are all the same. So the walk must open the closures and compare their bodies.

### 19.20.2 The comparison with the rival

The source of nano-lean shows the same steps as engine V:

- The infer of an application uses a dummy argument when the codomain does not use the argument, and it keeps a memo of the instance of a Pi with an argument.
- The infer keeps one table for closed terms and one for open terms.
- The equality first tests the pointers, then reads a table of verdicts, then does a bounded structural compare with no force step (`same`, with a fuel of 512), and then does the full compare with whnf, the proof irrelevance test and the lazy delta loop.
- The compare of two binders is the same as `v_eq_binding`.

The rival also compares two closures by their code and their environment, so it also walks the equal values of 19.20.1. Thus the count of the steps is near the same, and the gap is the cost of one step.

### 19.20.3 The cost of one step

The callgrind profile of 19.19, without the SHA-256 steps, has 47.57 G. The next table gives the self count of each source file that has more than 1 G.

| File | Self count |
|---|---|
| `veval.rs` | 6.90 G |
| `vvalue.rs` | 6.34 G |
| `hash.rs` (before 19.19.3) | 5.04 G |
| `expr.rs` of the store, the decode of a node | 5.03 G |
| The index of a slice (`core::slice::index`) | 3.99 G |
| The `Vec` steps (`alloc::vec`) | 3.25 G |
| `table.rs` of the store | 3.15 G |
| The parse of the input (`fast.rs`) | 2.88 G |
| `vinfer.rs` | 2.20 G |
| `ids.rs` of the store | 1.29 G |
| `vdefeq.rs` | 1.22 G |
| `memo.rs` | 1.01 G |

The rows of the decode of a node, the index of a slice, the `Vec` steps and the handles of the store are about 13.5 G, which is 29% of the profile. These costs come from the form of the verified subset. A node of the store is a list of words, and each read decodes a tag and the fields from it. Each value of engine V is an index into an arena, and each read has a bounds check. The rival reads a node with one load through a pointer and compares two values with one pointer compare.

The bounds checks and the decode do not stay in one function. They are in about 25 functions, so a local change in one function gives a small gain (19.16.3). The step that changes them is a change of the layout.

### 19.20.4 The next designs

These designs come from 19.20.1 and 19.20.3. Each design must keep the verdicts and the subset rules of the core.

1. A compare of two closures by their terms. The arena already gives one handle to two equal values and to two equal environments, so the cause of 19.20.1 is not a missing table. A scratch build put each top Pi pair of the argument check of `init` in a class by the parts of the two closures that differ. In about 220 000 of the 310 000 pairs, the body term, the length of the environment and the level substitution all differ. Usually one side is the type of a constant under a level substitution, and the other side is a term with the levels written in it. A kernel that works on terms compares these two sides with a walk of the terms and no eval. 19.21 gives this compare.
2. A check of a lambda argument against the domain. When the argument is a lambda and the domain is a Pi, the check can use the domain as the expected type, and does not make a new Pi for the compare. The scratch counts give a gain of about 3% to 4%.
3. A node layout with fixed fields. If the tag and the first fields of a node are at fixed places, a read is one load and one bounds check. This changes the store, so it needs a decision in spec 04.
4. Values with their kind in the handle. If a handle keeps the kind of the value in its low bits, a compare of two kinds does not read the arena.

Designs 1 and 2 do not change the store, so they come first. Each step is measured against main in the same batch, and only a step that gives a gain is merged.

### 19.20.5 A note on the Arena tests

19.19.3 gives 17 Arena tests with exit code 2. These tests use Lean 4.29.1, and the check needs `--profile v4.35` for them, as in `scripts/arena-run.sh`. With this flag, the 225 Arena tests give the expected verdicts and 0 disagreements with `--confirm all`.

## 19.21 The compare with no eval

The module `vsame` compares two values by their form, with no eval, no force and no unfold. Two terms compare in lock step. A bound variable of a term reads the entry of its environment, and a level of a term goes through the level substitution. A suspension compares by its term, and a closure compares by its body. A neutral value compares with an application term from the last argument to the head. The compare keeps a count of the binders that each side opened in the walk. The innermost binders of the two counts are shared, and a bound variable of a shared binder must have the same index on the two sides.

A true result means that the two sides are the same term after the substitution of their environments and their level substitutions. So the two values are definitionally equal by reflexivity, and two levels compare with `level::is_equivalent`. A false result only means that the compare did not find the equality. The fuel `SAME_FUEL` of 512 steps limits one call.

`v_eq_binder` uses the compare after the domains, before the eval of the two bodies under a local. It does not use the compare for a typed closure against a closure that is not typed, because the body of a typed closure gives a type and not a value.

The base of each measure is main with the hash of 19.19.3. A scratch build of `init` gives these counts of engine V. The work is the sum of 19.20.

| Build | Work | `v_eq_binder` calls that the compare ends |
|---|---|---|
| The base | 38.48 M | |
| The compare of two bodies with a term on each side | 36.61 M | 170 277 of 460 806 |
| The compare with values and terms, in `v_eq_binder` | 35.93 M | 312 855 of 408 319 |
| The same compare also at the start of `v_eq`, before the force step | 34.61 M | |

The work does not count the steps of the compare. The last row has the least work, but it uses more instructions: `init` goes from about 44.3 G to about 48.5 G, and `std` from about 80.2 G to about 89.5 G. At the start of `v_eq`, a compare that fails walks the two values, and then the structural compare calls `v_eq` on each pair of arguments, so the walk is done again at each level. The same compare only for two suspensions at the start of `v_eq` also used more instructions than the compare in `v_eq_binder` alone. So only `v_eq_binder` uses the compare.

This machine had a high load during the measures, and one run of a build moved by up to 10%. The table gives the least count of three runs in turns of each build, with one thread.

| Build | `init` | `std` |
|---|---|---|
| The base | 43.91 G | 80.78 G |
| The compare in `v_eq_binder` | 43.15 G | 79.38 G |
| The same with a fuel of 128 | 43.10 G | 79.59 G |

The gain is about 1.7% on `init` and on `std`. The work count of engine V does not change with the load:

| Input | The base | The compare in `v_eq_binder` |
|---|---|---|
| `init` | 38.48 M | 36.20 M (-5.9%) |
| `std` | 67.73 M | 61.60 M (-9.0%) |

Engine V accepts the same 115 844 declarations of `init`. On `std` it accepts 200 104 declarations, and the base accepts 200 106. The compare does not stop engine V. A test build counted each stop inside the compare, and there was none. A different set of memo entries sends two compares to the cut of `TRY_WORK` (19.19.2), so engine R checks these two declarations. With `--confirm all`, `init`, `std` and the 225 Arena tests give 0 disagreements, and each Arena test gives the expected verdict.

## 19.22 The check of a lambda against a pi type

The argument check of `v_pi_terms` infers the type of each argument and compares it with the domain of the pi type. For a lambda argument, the infer makes a pi type with a typed closure (19.6). The compare then evaluates the two codomains under a local, and the typed closure infers the body of the lambda again in the infer mode. The compare with no eval (19.21) cannot end this compare, because a typed closure never matches a closure that is not typed.

The test build checks a lambda argument against the pi type directly. If the whnf of the domain with no delta is a pi type, the check compares the domain of the lambda with the domain of the pi type. Then it checks the body of the lambda under a local against the codomain of the pi type. A body that is a lambda goes through the same check. Another argument uses the infer and the compare as before.

The counts of engine V go down:

| Input | Count | The base (#342) | The check of a lambda |
|---|---|---|---|
| `init` | infers | 3 550 106 | 3 224 029 (-9.2%) |
| `init` | eqs | 1 708 088 | 1 392 924 (-18.5%) |
| `std` | infers | 6 095 700 | 5 446 517 (-10.6%) |
| `std` | eqs | 3 347 089 | 2 732 299 (-18.4%) |

The count of evals does not change. The load of this machine was too high for a local count of instructions, so the counts are from callgrind in CI. Callgrind does not run the SHA instructions of the CPU (08), so the table gives each count without the portable `sha256::compress`:

| Input | The base (#342) | The check of a lambda |
|---|---|---|
| `init` | 43.93 G | 43.57 G (-0.8%) |
| `std` | 75.94 G | 75.40 G (-0.7%) |

With `--confirm all`, `init` and `std` give 0 disagreements. The gain is less than 1%, so the change is not merged (M13, #344). The count of eqs goes down by 18%, but the instructions go down by less than 1%, so each compare that the check removes was cheap.

## 19.23 The profile after the compare with no eval

The callgrind profile of `init` on main after #342 has 91.59 G instructions. Of these, 47.66 G are in the portable `sha256::compress`, because the input is hashed during the parse and again by `confirm` (08). The walk of `Axioms::of_expr` uses 1.86 G, and it runs only for the JSON report. The Arena run does not do these two costs on its CPU.

The rest is about 42 G. The parse with the hash-cons of the terms uses about 6.7 G. The check of the declarations uses about 35 G, and engine V uses about 30 G of it. The self cost by file, without the two costs above:

| File | Self cost | Part |
|---|---|---|
| `vvalue.rs` (values, environments, spines) | 5.93 G | 13.7% |
| `veval.rs` (eval, masks, prune) | 5.88 G | 13.6% |
| `rulean-store` `expr.rs` (node read, intern) | 4.97 G | 11.5% |
| The bounds checks of the slices | 3.75 G | 8.7% |
| `Vec` | 2.97 G | 6.9% |
| `table.rs` (the open address tables) | 2.90 G | 6.7% |
| The fast NDJSON parse | 2.88 G | 6.7% |
| `vinfer.rs` | 2.15 G | 5.0% |
| `fxhash.rs` | 2.10 G | 4.9% |
| `ids.rs` | 1.30 G | 3.0% |

No function has more than 9% of the self cost. The masks of the terms, the prune of the environments and the test that two environments agree (`v_mask_at`, `v_prune_at`, `v_agree`) use about 4.7 G together. The mask memo has a hit for most calls, so most of this cost is the call, the read of the loose range and the hash, and not the walk.

### 19.23.1 The hash-cons of the neutral values

The counts of the source lines show that about 90% of the calls of `mk_neu` make a new value, and about 60% of the calls of `push_env` find an environment that is in the table. A test build made each neutral value with one or more arguments with no probe of the value table and no entry in it. A local with no arguments stayed in the table, because engine V needs one handle for each local.

| Count of `init` | The base (#342) | No hash-cons of the neutral values with arguments |
|---|---|---|
| Instructions (callgrind) | 91.59 G | 114.75 G |
| evals | 9 448 325 | 16 848 839 |
| eqs | 1 708 088 | 6 056 285 |
| unfolds | 1 031 952 | 3 695 929 |
| Declarations that engine V declines | 28 | 38 |

The hits of the hash-cons are few, but they give the memos of `v_whnf`, `v_eq` and the unfold one entry for two values that two paths made. Without them, engine V does the same work again. So the hash-cons of the values stays, and the change is not merged.

## 19.24 The fixed-field layout of the term nodes

The M13 plan (#344) asks if a node layout with fixed fields can remove a structural cost. In the store of 04, a read of a node gives the kind from the handle, reads the per-kind array and decodes the side fields (`get_id` and `side_id`). The 19.23 profile gives about 2.5 G to this decode on `init`, so engine V does about 110 M node reads.

A microbenchmark measures the gain before the change. It parses `init`, lists the 6 137 092 frozen nodes and shuffles them. For each node, it reads the node and the loose range of each child and reads each child. The walk does 152 313 120 reads. The "store" mode reads the store of 04. The "flat" mode copies each node into one `Vec<Expr>` with dense child handles and one `Vec<u32>` of loose ranges, then drops the store and does the same walk. An `Expr` has 20 bytes. The counts are instructions on this machine, two runs each:

| Mode | Run 1 | Run 2 |
|---|---|---|
| Parse only | 9.71 G | |
| Parse and flat copy | 10.21 G | |
| Store walk | 13.01 G | 13.18 G |
| Flat walk | 12.72 G | 12.98 G |

The store walk uses about 3.39 G, or about 22 instructions for each read. The flat walk uses about 2.64 G, or about 17 instructions for each read. The difference between the two runs of one mode is about 0.2 G, so the result is approximate.

The fixed layout removes about 5 instructions for each read. With about 110 M reads, the gain on `init` is about 0.55 G, or about 1.3% of the 42 G of 19.23. The change touches the store, the pack format, the FFI, the App blocks and the handles, and it adds about 40 MB of memory on `init` for the 20-byte nodes. The gain is near the error of the microbenchmark and the change is large, so the layout of 04 does not change. A read of a node costs about 22 instructions, and most of this cost is the bounds checks, the tier test and the kind match, not the decode. The next M13 steps make fewer reads, and do not make each read cheaper.

## 19.25 Two changes of the parse

The parse uses 6.71 G of the callgrind count of `init` on main (19.23). The App lines are 5.23 M of the 6.50 M lines. Two changes on the branch `perf/parse-ie` make the work of one line smaller:

1. `Store::load_app` puts an App node of the parse into the frozen tier with one probe of the frozen table. It does not do the tests of the base, the scratch tier and the budget of `intern_expr` when the next node cannot make the frozen table grow. In the other cases it is `mk_app_once`.
2. The index `K` of a new expression (`"ie":K`) usually is the next index of the table, because the indices of an export go up by one (05.4). The parser keeps the ASCII digits of the next index, and reads `K` with one compare of a masked word. If the compare fails, `Cur::num` reads the number.

A third change, a count of the digits of `Cur::num` with three adds in place of three compares, gave no change of the count of `Cur::num` (81 instructions for each call), so it is not part of the branch. A fourth change compared the last part of a fixed text with one masked word. It made the local count larger, so it is not part of the branch.

The counts are from callgrind in CI, without the portable `sha256::compress` (08):

| Input | Count | main (#346) | `perf/parse-ie` |
|---|---|---|---|
| `init` | Parse | 6.71 G | 6.31 G (-6.0%) |
| `init` | Calls of `Cur::num` | 19.99 M | 13.85 M |
| `init` | Total | 43.93 G | 43.52 G (-0.92%) |
| `std` | Parse | 10.63 G | 10.05 G (-5.5%) |
| `std` | Total | 75.94 G | 75.36 G (-0.77%) |

With `--confirm all`, `init` and `std` give 0 disagreements, and the 225 Arena tests give the expected verdict. The gain is less than 1% on both inputs, so the branch is not merged (M13, #344).

The parse now uses about 970 instructions for each line, and nano-lean uses about 390 for each line of its import (18.4). The two changes remove only the tests around the work. The rest of the cost is the work: the hash and the probe of each node, the side record, and the read of each number and each fixed text with the checks of the bounds and the overflows. A parse of at most 3 G (18.5) thus needs a different method, and not smaller steps of this method.

On this machine (macOS), two runs of the same build of the parse differ by up to 0.4 G of instructions, so the local count cannot measure a change of this size. Each measure of 19.25 is from callgrind in CI.

## 19.26 A mask of the loose bound variables in the store

nano-lean keeps a 32-bit mask of the loose bound variables in each term (09.3). Engine V makes this mask with `v_mask_at`, which walks the term and keeps the result in a direct-mapped memo. On `init`, `v_mask_at` has 32.81 M calls and uses about 2.0 G of self cost and 2.49 G of inclusive cost (19.23). The branch `perf/store-mask` measures if a mask in the store removes this cost.

On the branch, the store keeps a 64-bit mask for each node in one array for each kind, next to the side records. `intern_expr` makes the mask of a new node from the masks of its fields, with the rules of `v_mask_at` and with no limit of the depth. `Store::expr_mask` reads the mask of a handle, and `v_mask_at` uses it before the memo. A node of a shared base has no mask, so `v_mask_at` then walks the term as before.

The counts are from callgrind in CI, without the portable `sha256::compress` (08):

| Input | main (#347) | `perf/store-mask` |
|---|---|---|
| `init` | 43.93 G | 44.62 G (+1.6%) |
| `std` | 75.94 G | 77.03 G (+1.4%) |

With `--confirm all`, `init` and `std` give 0 disagreements, and the 225 Arena tests give the expected verdict.

The self cost of `v_mask_at` on `init` goes down from about 2.0 G to about 0.7 G, but `Store::expr_mask` uses about 2.1 G, or about 48 instructions for each call. A read of the mask decodes the handle, tests the tier and the base, and does the bounds checks, as a read of a side record does (19.24). This cost is not less than the cost of the probe of the memo that it replaces, because most calls of `v_mask_at` hit the memo. The masks of the new nodes also add cost to `intern_expr` and to the parse. The array adds 8 bytes for each node, or about 49 MB on `init`.

The mask of nano-lean is cheap because a term of nano-lean is a pointer to its fields, so the mask is one load. In the store of 04, each read of a node or a side record costs about 22 instructions (19.24). A cache of a property in the store thus does not make engine V faster when engine V already has a memo of that property. The branch is not merged (M13, #344). The next M13 steps make fewer reads of the store, and do not move a memo into the store.

## 19.27 A parse with no frozen table

The frozen table gives each term of the frozen tier one handle (04). On `init`, the parse does 6.63 M probes of this table, and only 0.19 M of them find a node. The other probes find a free slot, and the parse then puts the new node in that slot. The branch `perf/parse-notable` measures if the parse can skip the table. On the branch, the parse puts each node in the frozen tier with no probe and no put of the frozen table.

A build with counters gives these counts:

| Count | `init` | `std` |
|---|---|---|
| Probes of the parse that find a node | 192,673 | 421,539 |
| Probes in the check that find a frozen node | 49,152 | 209,977 |
| Probes of the frozen table while the scratch tier is on | 70,090 | 279,840 |

The branch is not correct. With `--confirm all`, `init` and `std` stop with exit code 1, and 104 of the good Arena tests fail with `ExportMismatch` or `BadCtor`. Three parts of the checker need one handle for each term:

1. `expr_equal` (`crates/rulean-core/src/expr.rs`) gives false for two terms with no binder if their handles are not the same (11.17). With two handles for one term, two equal terms are not equal.
2. The checks of an inductive type, for example `compare_ctor`, compare the types of the export with the types that the checker makes. These checks then fail with `ExportMismatch` or `BadCtor`.
3. In the check, a term in the scratch tier must have the handle of the same term in the frozen tier. This needs each frozen node in the frozen table, and the 49,152 hits on `init` show that this case occurs.

A parse with a probe only for some nodes does not help. A new node needs the walk to a free slot for its put, and this walk is the same walk as the probe. The parse can only skip the compare of the full node, which is rare because the hash and the kind must agree first.

The counts are from callgrind in CI on main, without the portable `sha256::compress` (08). On `init`, `probe` uses 0.80 G inclusive for 6.63 M calls (1.8% of 43.93 G), and `intern_expr` uses 2.20 G inclusive. The 0.80 G is the limit of the gain of a change of the frozen table in the parse, so the branch is not merged (M13, #344).

The parse uses 6.71 G on `init`. The largest part of the self cost is `Cur::num` (1.64 G for 19.99 M calls), `fast_line` (1.04 G) and the puts and the probes of the tables. The gap to the 3 G of 18.5 is thus in the read of the text and in the work for each node. The table is not the cause.

## 19.28 A mask of the arguments that a definition uses

nano-lean compares two neutral values with the same head only on the arguments that the head can use. If the head is a definition, an argument that the body of the definition does not use cannot change the value, so a compare of this argument is not necessary. The branch `perf/eq-arg-use` adds this mask to `v_eq_struct` (`crates/rulean-core/src/vdefeq.rs`). For a definition `c` with `n` arguments, `v_arg_use` peels at most 32 `Lam` nodes of the value of `c`, and sets bit `i` if the body has the bound variable of argument `i`. A memo keeps the mask at the key (`c`, `n`). An argument at a position of 32 or more is always compared.

The mask is sound. With `--confirm all`, `init` and `std` give exit code 0 and 0 disagreements, and the 225 Arena tests give the correct verdict.

The counts are from callgrind in CI, without the portable `sha256::compress` (08):

| Input | main | `perf/eq-arg-use` | Change |
|---|---|---|---|
| `init` | 43.93 G | 43.94 G | +0.0% |
| `std` | 75.94 G | 76.03 G | +0.1% |

The counters of engine V on `init` change by less than 1%:

| Counter | main | `perf/eq-arg-use` |
|---|---|---|
| eqs | 1,708,088 | 1,692,864 |
| eq_hits | 1,501,949 | 1,476,488 |
| evals | 9,448,325 | 9,441,335 |
| unfolds | 1,031,952 | 1,033,019 |
| work (sum of the 7 counters of 19.20) | 36,198,884 | 36,145,833 |

The mask gives no gain, because it removes only 0.15% of the work. On `init`, the compare of the arguments of two neutral values runs 855,431 times and calls `v_eq` 886,424 times. The mask is thus applied to a small part of the work. Also, the hash-cons of the values (19.3) gives one handle for equal values, so most of the arguments that the mask skips are equal handles, and `v_eq` gives true for them at the first test.

Two other counts from the branch `exp/count-try` show where the work of the compare is not:

1. The session of engine V restarts 1 time on `init` and 3 times on `std`. Thus the session keeps its memos across the declarations, as the session of nano-lean does.
2. The structural tries that fail use 0.27 M of 36.20 M work steps on `init` (0.7%) and 1.31 M of 61.67 M on `std` (2.1%). The tries that succeed use 9.70 M and 17.62 M. Thus a better choice of when to try the structural compare cannot give a large gain.

The branch is not merged (M13, #344).

## 19.29 The work of engine V that is not necessary

19.28 shows that the structural tries that succeed use 9.70 M of the 36.20 M work steps on `init`. This section measures if a part of this work, or of all the work, is not necessary. The branch `exp/try-class` adds counters for the measure only, and it is not for merge.

### 19.29.1 The binder compares that the compare with no eval misses

`v_eq_binder` first tries the compare with no eval (`v_same_body`, 19.21). If this compare fails, the two bodies are evaluated under a local and compared. The branch keeps the first pair of nodes that made the compare with no eval fail, and it adds the work of the eval and the compare that follow. Only the outer binder compare counts its work, so no work counts two times.

| Count | `init` | `std` |
|---|---|---|
| Binder compares after the domains | 641,098 | 1,332,835 |
| The compare with no eval gives true | 329,151 | 750,738 |
| The work after a fail, outer compares only | 2.74 M | 6.24 M |
| Of this work, the compares that give true | 2.39 M | 5.20 M |

The work of the compares that give true goes into these classes:

| Class | `init` | `std` |
|---|---|---|
| One closure is typed and the other is not | 65.0% | 61.4% |
| The fuel of `SAME_FUEL` is spent | 10.4% | 10.6% |
| No class (for example two different bound variables) | 8.0% | 8.7% |
| An application of the term against a neutral value with no arguments | 4.8% | 5.2% |
| All other classes, each 3.1% or less | 11.8% | 14.1% |

A typed closure gives the type of the body of a lambda (19.6), so its compare infers the body of the lambda. This inference is the check of the lambda, and the check must do it one time. 19.22 removes some of these compares and gives less than 1%. The other classes use about 0.84 M work steps on `init` (2.3%) and about 2.0 M on `std` (3.3%). Thus a better compare with no eval can remove at most about 3% of the work.

### 19.29.2 The work that is done again

The memos of engine V are direct-mapped, so a new entry can remove an old entry. The branch keeps the key of each eval, infer and equality that has a miss in its memo, in a set with no limit. A miss with a key that is already in the set is a repeat. The branch also adds the work of each repeat that is not inside another repeat.

| Count of `init` | Misses | Repeats | Work of the repeats |
|---|---|---|---|
| eval | 9,448,325 | 380,324 (4.0%) | 157,098 |
| infer | 3,550,106 | 120,688 (3.4%) | 309,476 |
| equality | 1,708,088 | 107,497 (6.3%) | 123,829 |

The repeats use 0.59 M of the 36.20 M work steps (1.6%). A memo with no loss thus removes at most 1.6% of the work.

### 19.29.3 Result

Engine V does each eval, infer and equality of a key almost one time, and the compares that the compare with no eval misses are mostly the check of the bodies of the lambdas. So the count of the work steps of engine V is near the least count for its keys. With 19.20.2, which finds that nano-lean does near the same steps, the gap of the check is the cost of one step, and not the count of the steps. 19.24 and 19.26 show that this cost comes from the reads of the store and of the arena, with the bounds checks and the decode of the verified subset. No change in 19.21 to 19.29 removes more than about 3% of this cost.

## 19.30 The end of M13

M13 (#344) ends with this section. The state on main at the end of M13:

| Input | Callgrind in CI, without `sha256::compress` | Without the axiom walk of the JSON report | Goal of 01 |
|---|---|---|---|
| `init` | 43.93 G | about 41.3 G | 22.4 G |
| `std` | 75.94 G | | 34.6 G |

The profile of CI runs with `--report`, so its count has the walk of `Axioms::of_expr` (2.59 G inclusive on `init`). The Arena command has no `--report`, so it does not do this walk.

The steps 19.22 and 19.24 to 19.28 each give less than 1%, or they give a wrong verdict, so they are not merged. 19.29 shows that engine V does near the least count of work steps for its keys. Thus the gap to the goal is the cost of one step. This cost comes from the reads of the store and of the arena in the verified subset, with the bounds checks and the decode of each node.

A change of this cost needs a hot path outside the verified subset, with pointers and a fixed node layout. This change is a change of the trust model of rulean, and it is not part of the plan. Thus the goal of 01 is not met. The rival counts of 18.2 and the count of about 41.3 G give these ratios on `init`: rulean is about 1.6 times slower than nano-lean, about 5.7 times faster than nanoda and about 10 times faster than official. The rival counts include the hash work of each rival, and the rulean count does not include `sha256::compress`, so these ratios are approximate.

## 19.31 Engine V against the rivals, test by test

This section compares rulean v0.11.0 with the rivals on each Arena test. It finds the declarations that engine V gives to engine R, and the cause of each one.

### 19.31.1 The counts

The rulean counts are `perf stat -e instructions:u` of the release binary of v0.11.0 (PGO) on server4 (x86_64), with `--profile v4.35`. The rival counts are the Arena results of 2026-11-30 (rev e38a7d3f). The 238 verdicts are correct.

| Kernel | Sum of the 44 perf tests | rulean is faster by | Perf tests where rulean is 10 times faster |
|---|---|---|---|
| rulean, 1 thread | 111.3 G | | |
| rulean, 4 threads | 158.7 G | | |
| nanoda | 1108.0 G | 9.96 | 14 |
| official v4.35.0 | 1327.7 G | 11.93 | 24 |
| sokonanoda | 192.3 G | 1.73 | 4 |
| rpylean (43 tests) | 194.5 G | 1.75 | 1 |
| mathgraph | 183.6 G | 1.65 | 4 |
| nano-lean | 100.8 G | 0.91 | 2 |
| gruszka | 97.7 G | 0.88 | 1 |
| kefir | 85.6 G | 0.77 | 0 |

Four tests use 81.1 G of the 111.3 G:

| Test | rulean | nanoda | official | nano-lean | gruszka | kefir |
|---|---|---|---|---|---|---|
| `magma-list-deep-n36` | 25.03 G | 225.99 G | 212.73 G | 2.55 G | 2.63 G | 2.43 G |
| `grind-field-kernel-cancel` | 20.15 G | 123.48 G | 154.56 G | 12.93 G | 14.67 G | 22.21 G |
| `short-circuit-and-bad` | 18.08 G | 22.37 G | 37.06 G | 3.22 G | 8.51 G | 2.73 G |
| `gf3-matrix-product` | 17.86 G | 17.34 G | 10.91 G | 5.00 G | 6.65 G | 4.62 G |

### 19.31.2 Where the time goes

In each of these four tests, engine V accepts each declaration except one to twenty. Engine R checks the declined declarations, and engine R uses almost all of the count. A run with `--engine R` gives about the same count as the default run (15.45 G on `gf3-matrix-product`, 25.04 G on `magma-list-deep-n36`, 17.98 G on `short-circuit-and-bad`). So the work of engine V before it declines is small, and the cost is the work of engine R.

A measure build records the first stop of each declined check. The table gives the causes on the perf tests and on `init` and `std`.

| Cause | Tests |
|---|---|
| The compare of a pair stopped on the bound of `v_try_struct`, and no side of the pair can unfold, so `v_eq` gave a false that is not a result. In an argument check this stops the check (site `vinfer.rs` of the argument type). | the four magma tests, `gf3-matrix-product`, 19 declarations of `init`, 79 of `std` |
| The same stop of `v_try_struct`, and the check then gave false with no other stop | `grind-field-kernel-cancel` (20 declarations), `short-circuit-and`, `loop-unfolded-once`, `discarded-argument-match`, `shared-subterm`, `proj-lazy-struct`, and the bad tests |
| The depth bound `V_RED_DEPTH` | 9 declarations of `init`, 5 of `std` |

In each declined check of the perf tests, the count `try_stops` of the report is the same as the count `declined`.

### 19.31.3 The gap in `v_eq_core`

`v_try_struct` compares two values as applications with a work bound of `TRY_WORK`. A stop on this bound gives false. This is correct when a side can unfold, because the lazy delta loop then finds the equality. But if both sides have height 0, as `Eq Bool (decide p) true` against `Eq Bool true true`, the loop ends at once, and no step compares the arguments again. So engine V gives false for two values that are equal, and it writes this false into its eq memo.

A `decide` proof has this form. The type of `Eq.refl true` is `Eq Bool true true`, and the argument check compares it with `Eq Bool (decide p) true`. `Eq` cannot unfold, and the compare of `decide p` with `true` is the full computation, which is much more than `TRY_WORK`.

The rivals do not have this gap. nano-lean does a bounded compare with no force step (`same`, with a fuel of 512) and then the full compare (19.20.2). The official kernel compares the arguments with no bound.

The fix: `v_eq_core` keeps the pair of the last stopped compare. If the loop ends with the same pair and no step after the loop changes it, `v_eq_core` compares the pair again with the bound of 19.31.6 (`v_retry_struct`).

### 19.31.4 The measures of the fix

The table gives the instruction counts of a build without PGO, on the tests that change by more than 0.1 G. The sum of the 44 perf tests goes from 127.72 G to 112.05 G (-12.3%).

| Test | Before | With the fix | Stop site with the fix |
|---|---|---|---|
| `magma-list-deep-n36` | 28.20 G | 7.94 G | none |
| `grind-field-kernel-cancel` | 23.70 G | 5.95 G | none |
| `magma-list-deep-n21` | 3.32 G | 0.71 G | none |
| `short-circuit-and` | 1.13 G | 0.61 G | none |
| `magma-list-pair-n21` | 9.71 G | 26.65 G | fuel or arena size |
| `gf3-matrix-product` | 19.12 G | 24.32 G | fuel or arena size |
| `short-circuit-and-bad` | 22.12 G | 23.94 G | depth |
| `magma-list-pair-n7` | 1.21 G | 2.27 G | none |
| `ite-taken-branch-bad` | 3.28 G | 3.75 G | depth |
| `init` | 45.48 G | 46.08 G | depth (19 declarations) |
| `std` | 82.64 G | 83.30 G | depth (29 declarations) |

A measure build counts the work of each retry. The retry of `magma-list-deep-n36` uses between 1M and 4M work and succeeds. The retry of `magma-list-pair-n21` uses between 4M and 16M work and stops on the fuel. The retry of `gf3-matrix-product` uses less than 65k work, but it stops on the arena size, because each step makes a `Nat` literal of about 9500 limbs.

A second measure build turns the retry on for one group of declarations of `init` at a time. The loss of 0.53 G has two parts of about the same size.

| Group | Declarations | Change |
|---|---|---|
| The retry succeeds, and engine V accepts the declaration | 9 (`String.fromUTF8Lossy` alone is +0.24 G) | +0.30 G |
| The retry stops on the depth bound `V_RED_DEPTH`, and engine R checks the declaration | 19 | +0.25 G |

A larger depth bound does not help. With `V_RED_DEPTH` at 8192, `init` declines 3 declarations and uses 46.24 G, `std` declines 3 and uses 86.93 G, and `short-circuit-and-bad` uses 27.69 G. On these declarations, engine V is slower than engine R.

The cycle counts of `init` on server2 show no change outside the noise (97.4 G and 88.1 G without the retry, 96.5 G and 93.6 G with it). So the instruction count is the measure that this section uses.

### 19.31.5 Where engine V is slower than engine R

Engine V is the faster engine when the work has much sharing. `magma-list-deep` builds terms that share subterms at each level, and the hash-consed values of engine V compare each shared pair once. Engine R has no sharing across lookups (19.16.3), so it does the same work again at each level.

Engine V is the slower engine on a long closed computation with no sharing, as a `decide` proof or a product of large numbers. Each step of engine V makes a value in the arena and finds it in the hash table, and each value stays until the end of the check. The Krivine machine of engine G (`ground.rs`) keeps no table of values, so a step has no hash and no table insert. With all bounds raised, engine V checks `magma-list-pair-n21` in 25.4 G, and engine G checks it in 8.2 G. nano-lean uses 13.38 G.

nano-lean and the official kernel have one engine, so they do not pay twice for a declaration. rulean pays twice when engine V does a long computation and then declines.

### 19.31.6 A bound for the retry

The retry has its own bound: at most `RETRY_WORK` (1<<23) work and at most `RETRY_BYTES` (256 MiB) of arena growth. A stop on this bound stops the check, and engine R checks the declaration. The arena size is checked in `v_spent` while a retry runs, because a `Nat` computation can grow the arena with few unfolds, and `v_unfold` is the only other site that checks the arena size. Outside a retry, `v_spent` does not read the arena size.

The bounds come from the measures of 19.31.4. The retry of `magma-list-deep-n36` uses less than 4M work and less than 256 MiB. A first try with 1<<22 work and 128 MiB stopped this retry, and the test went to 31.37 G.

| Test | Before | Fix with no bound | Fix with the bound |
|---|---|---|---|
| `magma-list-deep-n36` | 28.20 G | 7.94 G | 7.93 G |
| `grind-field-kernel-cancel` | 23.70 G | 5.95 G | 5.96 G |
| `magma-list-pair-n21` | 9.71 G | 26.65 G | 15.47 G |
| `gf3-matrix-product` | 19.12 G | 24.32 G | 20.05 G |
| `init` | 45.48 G | 46.08 G | 46.11 G |
| `std` | 82.64 G | 83.30 G | 83.37 G |
| Sum of the 44 perf tests | 127.72 G | 112.05 G | 96.63 G |

The 238 verdicts are correct, and the 452 tests of the workspace pass.

### 19.31.7 Decision

The fix with the bound is merged. It decreases the sum of the perf tests by 24.3%, and it increases `init` by 1.4% and `std` by 0.9%. The loss on `init` comes from declarations where engine V is slower than engine R (19.31.4), and a bound of work cannot find these declarations before the work is done.

The table gives the sums of the 44 perf tests of the fast rivals in the Arena results, and the ratio to rulean with the fix (96.63 G, no PGO). The PGO build of v0.11.0 used 13% less than the build without PGO, so the ratios of a PGO build are about 15% higher. `mini` (37.87 G) is not in the table, because it declines 27 perf tests and stops on its time bound on 12.

| Kernel | Sum | Ratio |
|---|---|---|
| kefir | 85.59 G | 0.89 |
| gruszka | 97.69 G | 1.01 |
| nano-lean | 100.78 G | 1.04 |
| nanoda | 1108.04 G | 11.47 |
| official | 1327.72 G | 13.74 |

The goal of 10 times the fastest rival is not met on the perf tests. The tests where rulean is behind each rival are `short-circuit-and-bad` (23.94 G against 2.73 G for kefir), `gf3-matrix-product` (20.05 G against 4.62 G), `magma-list-pair-n21` (15.47 G against 13.38 G for nano-lean) and `magma-list-deep-n36` (7.93 G against 2.43 G). In the first three, engine V declines and engine R does a long closed computation. So the next step is engine G, and not engine V: a memo of the iota steps on closed major premises (design 2 of 19.16.5), and a cost of a `Nat` product that is near the cost of the rivals.


## 19.32 Engine G on terms with free variables

### 19.32.1 A correction to 19.31.7

19.31.7 says that engine R does a long closed computation in `short-circuit-and-bad`. This is not correct. The declaration states `(true && eqA 600 (unpack 600 11 p) (unpack 600 11 q)) = (true && Nat.beq p q)`, where `p` and `q` are free variables, and the proof is `Eq.refl`. So the computation is open. The test is a reject, and rule 2 of 05.1 makes engine R check the declaration that fails. So engine R does the full work on this test in each design of engine V.

### 19.32.2 The root cause

The source of the test is:

```lean
def pg (w m p i : Nat) : Nat := Nat.land (Nat.shiftRight p (w*i)) m
def unpack (n w p : Nat) : Array Nat := Array.ofFn (n := n) fun i => pg w (Nat.shiftLeft 1 w - 1) p i
def eqA (n : Nat) (t u : Array Nat) : Bool := Nat.all n fun i _ => t[i]! == u[i]!
```

`t[i]!` unfolds to `Array.getD`, then to a `dite` on `Nat.decLt i t.size`. `Array.ofFn` builds the array with 600 calls of `Array.push`, and `Array.push` is `List.concat` on the list of the array. So `t.size` is the length of a list that 600 `List.concat` steps build. The `Nat` extension gives the arguments of `Nat.decLt` to `nat_arg_whnf`, and engine R then forces the full spine of the list. Each `List.concat` step goes through `List.concat._f`, `List.concat.match_1`, `List.casesOn` and two `List.rec` steps.

The rule trace of engine R on the test has 937734 events: 566570 delta steps, 368758 iota steps and 2405 `Nat` steps. The elements of the list read `p` and `q`, but the length does not read them.

The callgrind profile of the test (24.47 G) gives this split:

| Function | Inclusive | Calls |
|---|---|---|
| `inst_rec` (the outer calls) | 11.31 G | 1.66M |
| `Store::mk_app` | 7.65 G | |
| `Store::intern_expr` | 6.26 G | 15.16M (11.07M from `mk_app`) |
| `Checker::canon` | 1.97 G | 4.23M |
| `Memo::insert_at` | 1.56 G | 9.58M |
| `Memo::rebuild` | 1.22 G | 378 |

So each step of engine R makes new terms by substitution, and each new term goes through the hash-consed store. This is the cost of 19.16.3 again: engine R has no sharing across the steps, and each step makes and interns its result.

### 19.32.3 Why engine G did not run

Engine G (`ground.rs`) computes a scalar with a call-by-need Krivine machine, and it makes no new terms. `nat_arg_whnf` tries `ground_scalar` before `whnf`. But `ground_ok` rejected each term with a free variable, so engine G did not run on `t.size`.

The machine is lazy. An argument goes into a thunk, and the machine evaluates a thunk only when a step reads it. A step that reads a free variable bails (`Expr::FVar(..) => Ctl::Bail`). So when engine G gives a result, the steps did not read a free variable, and the result does not depend on a free variable, its type or its value. The result is the result of the same steps of engine R. The memo of failures `c_ground_fail` is cleared at each declaration (`tc.rs`), so a failure on a free variable of one declaration does not go to the next.

### 19.32.4 The change

`ground_ok` no longer has the condition `!has_fvar`. The term must still have no loose bound variable, it must be compound, and no mode may need the steps of engine R (the rule trace, the kernel diagnostics, the heartbeat and depth limits, the budget of an engine R query before engine F, and pinning). The same gate applies to `ground_scalar` and to `ground_cmp`.

A unit test (`nat_argument_with_a_free_variable` in `tests/tc.rs`) gives the `Nat` extension an argument with a free variable that the computation does not read, and an argument where the computation reads the free variable.

### 19.32.5 The measures

The instruction counts are of a build without PGO.

| Test | Before | After |
|---|---|---|
| `short-circuit-and-bad` | 23.94 G | 4.28 G |
| `init` | 46.11 G | 46.10 G |
| `std` | 83.37 G | 83.37 G |
| Sum of the 44 perf tests | 96.63 G | 76.96 G |

No other perf test changes by more than 0.05 G, and no exit code changes. The 238 verdicts of the Arena tests are correct, and `--confirm all` gives 0 disagreements on `init`, `std` and the Arena tests.

| Kernel | Sum | Ratio |
|---|---|---|
| kefir | 85.59 G | 1.11 |
| gruszka | 97.69 G | 1.27 |
| nano-lean | 100.78 G | 1.31 |
| nanoda | 1108.04 G | 14.40 |
| official | 1327.72 G | 17.25 |

rulean now uses less than each rival on the sum of the perf tests. The goal of 10 times the fastest rival is not met.

### 19.32.6 The tests where rulean is behind

| Test | rulean | Fastest rival |
|---|---|---|
| `gf3-matrix-product` | 20.05 G | 4.62 G |
| `magma-list-pair-n21` | 15.47 G | 13.38 G (nano-lean) |
| `magma-list-deep-n36` | 7.93 G | 2.43 G |
| `short-circuit-and-bad` | 4.28 G | 2.73 G (kefir) |

The next steps are the cost of a `Nat` product in `gf3-matrix-product`, the memo of iota steps of engine G (design 2 of 19.16.5), and the cost of a step of engine R. 19.32.2 shows that a step of engine R makes and interns each new term. A design where engine R makes fewer terms is a change of architecture, and it needs its own section.

## 19.33 Closed computations in engine V

### 19.33.1 The cost of `gf3-matrix-product`

The test multiplies three matrices over GF(3). Each matrix is packed in one `Nat`, and each product does 781 steps. Each step multiplies a number of about 610k bits by a number of about 781 bits, then it does an `xor` and a shift. Before this change, the test used 20.05 G instructions, and the schoolbook rows of `Nat.mul` were 39% of the profile.

The long operand of the product is a masked row of the packed matrix. In this operand, about 3% of the limbs are not zero. The schoolbook product adds one row for each limb of the short operand over the full long operand, so it multiplies each zero limb too.

### 19.33.2 The sparse product

`mul_school` (`rulean-nat/src/limbs.rs`) counts the limbs of the long operand that are not zero. If the short operand has two limbs or more and at most half of the limbs of the long operand are not zero, `sparse_rows` adds one row of the short operand for each limb of the long operand that is not zero. Otherwise the product uses the rows of 19.29 as before. The carry of a row goes up past the end of the row until it stops. The test `sparse_rows_agree_with_num_bigint` compares the product with `num-bigint` for long operands with a stride of 2, 7, 12, 13, 64 and 1000, in the two orders, with random limbs and with limbs that are all ones, and with a run of all ones limbs that makes a long carry.

With the sparse product, `gf3-matrix-product` uses 5.37 G. With engine R alone, it uses 4.21 G. So engine V used 1.16 G before it stopped.

### 19.33.3 Why engine V stopped

Engine V makes a value in the arena for each step, and the values stay in the arena until the reset of 19.13. Each `Nat` result of the test is a `Big` value of about 76 KiB. So the arena grows by more than 1 GiB with few unfolds, and engine V stops on `V_CHECK_BYTES` (or on `RETRY_BYTES` in a retry). Then engine R checks the declaration again from the start, and engine R gives the computation to engine G (19.32). Engine G keeps no value of a step after the step, and its collector frees the heap.

`magma-list-pair-n21` has the same form with a different bound. The declaration compares a closed `Bool` computation with `true`, as in a `decide` proof. Engine V unfolds the full computation with values in the arena, and it stops on `RETRY_WORK`. Engine R then gives the same compare to engine G in `ground_defeq`.

So in each test, engine V meets a closed computation that engine G can do, and engine V does it first with the wrong engine.

### 19.33.4 The change

Engine V gives the closed computations that it meets to engine G, at two sites (`vground.rs`).

1. The source of a `Nat` operation. `v_eval_app` records the source term of a value when the term is a binary `Nat` operation, the substitution is the identity, the term has no loose bound variable and at least one argument is not a literal. The record is in the memo `origin` of `VState`, and `VState::reset` clears it. `v_nat_step` reads the record before it computes the arguments of the operation. If engine G gives a `Bool` or a `Nat` literal for the source term, that literal is the result of the step.
2. A compare with a scalar. `v_eq_core` calls `v_eq_ground` after `whnf_core`. If one side is `Bool.true`, `Bool.false`, `Nat.zero` or a `Nat` literal, and the other side is a closed application of a constant, the hook can give the compare to engine G. `v_read` reads the other side back as a term, and engine G computes it. The result of the compare is true if the two scalars are equal, and false if not. This is the same compare as `ground_defeq` of engine R.

`v_read` reads back only the parts of a value that need no substitution: a constant applied to such values, a projection of such a value, a literal, a sort, a suspended term with the identity substitution and no loose bound variable, and a binder with an untyped closure, the empty environment and the identity substitution. A local of engine V gives no term. `v_read` visits at most 4096 nodes. Each value goes to the hook at most one time between two resets (the memo `origin`).

Engine G gives a result only when it computes a constructor or a literal (19.32.3). Each result of the two sites is thus the result of the same steps in engine V, and the change does not make a new accept. A false result of the compare is a false of a closed compare of two different scalars, which is correct, and rule 2 of 05.1 does not change: a declaration that engine V does not accept still goes to engine R.

### 19.33.5 Engine G is not always the faster engine

The first form of site 2 gave each compare to engine G at once. The sum of the perf tests went from 61.08 G to 65.74 G, because `grind-field-kernel-cancel` went from 5.94 G to 18.14 G. A profile of this test puts 85% of the count in engine G. A measure build counts the steps of engine G for each call of the hook:

| Test | Calls that engine G computes | Calls with more than 2^20 steps | Steps of engine G |
|---|---|---|---|
| `magma-list-pair-n21` | 9 | 1 | 37.4 million |
| `grind-field-kernel-cancel` | 51 | 20 | 91.3 million |

The 20 large calls of `grind-field-kernel-cancel` compare `Lean.Grind.CommRing.Expr.cancelInvs_cert ctx p q` with `true`, with about 4.5 million steps of engine G each. The same measure build also lets engine V compute each of these values before engine G, with its own bound. Engine V computes each certificate with less than 2^19 work, and the test used 5.94 G with engine V alone. So engine V is the faster engine on these certificates. On the large call of `magma-list-pair-n21` (`Decidable.decide (EquationLHS ...)` with `Nat.decidableForallFin`), engine V stops on the arena bound of 256 MiB after about 2.6 million work, and engine G computes the value with 37.4 million steps.

Two facts follow.

1. The hook must not give a value to engine G before engine V tries it. The hook now runs `v_probe` first. Engine V computes the value with at most 2^20 work (`PROBE_WORK`) and 64 MiB of arena growth (`PROBE_BYTES`). If engine V does not stop, the hook gives no result, and the compare goes on with the value that engine V computed. If engine V stops on these bounds, the state of engine V goes back to the state before the probe, as after a stop of `v_try_struct`, and engine G computes the value. The bound is twice the largest work of a certificate.
2. The hook must not run in `v_try_struct`. A compare there is a guess (19.8), and the probe does work that the check may not need. With the hook in `v_try_struct`, `std` used 84.47 G in place of 83.64 G. Now a counter `tries` of `VState` holds the nesting of `v_try_struct`, and the hook does not run while it is not 0. A pair that the try does not decide comes back in `v_retry_struct` (19.31.6), and the hook runs there.

### 19.33.6 The measures

The instruction counts are of a build without PGO on server4.

| Test | Before | Sparse product | Source hook | Compare hook first form | Probe and no hook in a try |
|---|---|---|---|---|---|
| `gf3-matrix-product` | 20.05 G | 5.37 G | 4.18 G | 4.18 G | 4.18 G |
| `magma-list-pair-n21` | 15.47 G | 15.47 G | 15.49 G | 9.35 G | 10.83 G |
| `magma-list-pair-n7` | 2.27 G | 2.27 G | 2.27 G | 0.86 G | 2.21 G |
| `grind-field-kernel-cancel` | 5.96 G | 5.96 G | 5.94 G | 18.14 G | 5.97 G |
| `init` | 46.11 G | 46.11 G | 46.28 G | 45.66 G | 46.31 G |
| `std` | 83.37 G | 83.37 G | 83.64 G | 83.54 G | 83.72 G |
| Sum of the 44 perf tests | 76.96 G | 62.28 G | 61.08 G | 65.74 G | 56.39 G |

No other perf test changes by more than 0.05 G against the source hook, and no exit code changes. The 238 verdicts of the Arena tests are correct, and `--confirm all` gives 0 disagreements on `init`, `std` and the Arena tests. On `magma-list-pair-n21` and `magma-list-pair-n7`, the probe costs 1.48 G and 1.35 G against the first form of the hook, because engine V does its 2^20 work before engine G. This is the cost of the rule that engine V tries first, and the first form cost 12.2 G on `grind-field-kernel-cancel`.

| Kernel | Sum | Ratio |
|---|---|---|
| kefir | 85.59 G | 1.52 |
| gruszka | 97.69 G | 1.73 |
| nano-lean | 100.78 G | 1.79 |
| nanoda | 1108.04 G | 19.65 |
| official | 1327.72 G | 23.55 |

On the sum of the perf tests, rulean is now more than 10 times faster than nanoda and official. It is not 10 times faster than the fastest rivals.

### 19.33.7 The tests where rulean is behind

The fastest rival of each test is from the Arena results of 2026-11-30. `gf3-matrix-product` (4.18 G against 4.62 G), `magma-list-pair-n21` (10.83 G against 13.38 G) and `grind-field-kernel-cancel` (5.97 G against 12.93 G) are now faster than each rival. These tests are still slower than the fastest rival:

| Test | rulean | Fastest rival |
|---|---|---|
| `magma-list-deep-n36` | 7.86 G | 1.33 G (rpylean) |
| `magma-list-pair-n7` | 2.21 G | 0.64 G (rpylean) |
| `short-circuit-and-bad` | 4.31 G | 2.73 G (kefir) |
| `refute-cheap-last` | 0.54 G | 0.01 G (kefir) |

The next steps are the cost of `magma-list-deep-n36`, where engine V does most of the work in `v_retry_struct`, and the cost of `init` and `std` (46.31 G and 83.72 G against the goals of 23.7 G and 36.4 G of 18.5).

## 19.34 The order of the argument compares, and the start cost of engine V

### 19.34.1 The cost of `refute-cheap-last`

`refute-cheap-last` declares `Eq (Prod N Bool) (Prod.mk (count 200) false) (Prod.mk (count 201) true)` as a theorem, and the check must give false for the compare of the two pairs. kefir uses 0.007 G instructions and nano-lean uses 0.013 G. rulean used 0.538 G. `refute-cheap-first` has the same pairs with the cheap field first, and rulean used 0.021 G on it.

Engine V declines this declaration, and engines F and R then check it. Both engines compared the arguments of `Prod.mk` from the first to the last. So they computed `count 200` against `count 201` first, which is about 64,000 iota steps. Engine R then did the same computation again in `try_eta_struct`, because the two sides are applications of a constructor of a structure. kefir compares a pair of constants before the other pairs.

### 19.34.2 Atoms first

`is_def_eq_app` of engine R and `conv_spines` of engine F now compare the arguments in two passes. The first pass compares each pair where both sides are atoms: a constant with no arguments, a literal or a sort. The second pass compares the other pairs. The result is the conjunction of the compares of all pairs, so the order does not change the result. Only the cost changes: an atom pair is cheap, and a false atom pair stops the compare before a pair that needs a long computation. The test of an atom reads the form of the term or the value, with no evaluation.

### 19.34.3 Structure eta on two applications of the same constructor

`is_def_eq_whnf` of engine R does not try structure eta when both sides are applications of the same constructor with all its arguments. For such a pair, structure eta compares the types, which are the same inductive type applied to the parameters, and then the fields. This is the compare of `is_def_eq_app` that failed before, so structure eta gives the same false at the same cost.

### 19.34.4 The start cost of engine V

After the change of 19.34.2, `refute-cheap-last` and `refute-cheap-first` used 11.7 M instructions each, and `--engine R` used 4.2 M. The parse of the file uses 1.3 M. A profile of 150 runs of the small test showed that `make_ready` of engine V filled a mask table of 2^20 entries of 16 bytes with the free key `Raw::MAX`. This loop used about 9 M instructions, so each check of a small export paid it once.

The first fix made the table start with 2^12 entries and grow by 2 bits up to 2^20, as the memos of 19.9. This saved the fill on a small export, but `init` and `std` used 0.15 G and 0.26 G more instructions. A version that grew in one step from 2^12 to 2^20 and kept the entries gave the same loss on `init`. So the loss came from each lookup and not from the growth: a lookup read the size of the table from memory and a counter of new entries was written. Both versions were not merged.

The merged fix keeps the table of 2^20 entries and changes the free key to 0. An entry is the key of the term plus 1 and the mask. The table is `vec![[0u64; 2]; 1 << 20]`, which the allocator gives as zero pages, so no loop writes the entries, and a lookup does the same work as before. The cost of a page moves to the kernel when the page is first written, and the Arena does not count kernel instructions.

### 19.34.5 The measures

The instruction counts are of a build without PGO on server4.

| Test | Before | Atoms first and the new mask table |
|---|---|---|
| `refute-cheap-last` | 537.96 M | 11.74 M |
| `refute-cheap-first` | 21.19 M | 11.74 M |
| `init` | 46.32 G | 46.36 G |
| `std` | 83.72 G | 83.81 G |
| Sum of the 44 perf tests | 56.39 G | 55.48 G |

| Variant | `init` | `std` |
|---|---|---|
| Before | 46.32 G | 83.72 G |
| Atoms first only | 46.32 G | 83.71 G |
| Mask table that grows by 2 bits only | 46.47 G | 83.98 G |
| Atoms first and the mask table that grows by 2 bits | 46.47 G | 83.98 G |
| Atoms first and the mask table that grows in one step | 46.45 G | 83.95 G |
| Atoms first and the mask table with the free key 0 (merged) | 46.36 G | 83.81 G |

The 238 verdicts of the Arena tests are correct, and `--confirm all` gives 0 disagreements on `init`, `std` and the Arena tests. On the small tests, rulean still uses about 7 M instructions more than engine R alone. A profile shows that this cost is spread over the start of the worker thread, the hash of the file, the allocation of the other tables of engine V and the store tables. No single table is the cause.

### 19.34.6 Where engine V spends time on `magma-list-deep-n36`

`magma-list-deep-n36` uses 7.87 G, and the fastest rival is rpylean with 1.33 G. The report of the check gives 3.41 M unfolds and 3.41 M fires of derived rules (spec perf/21) in engine V, and 189 k evals. A build that gives each closed compare to engine G with no probe of engine V (19.33.5) does not change the count of this test (7.86 G), so engine G does not run on it and the cost is in engine V.

A sample profile on server4 put 43% of the samples in `mk_neu` and 14% in `mk`, the hash-cons of engine V. A measure build with counters gave 4.46 M calls of `mk_neu` on this test, with 0.5 extra probes for each call, so the walks are short. server4 is an AMD virtual machine with no precise sampling, and a sample there falls on the instruction that waits for a cache miss. So a profile of samples on server4 is not a measure of the instructions that the Arena counts. The next profiles use `callgrind` on server3, which counts each instruction. Under `callgrind`, `sha256::compress` costs more than on the Arena, because valgrind does not run the SHA instructions of the CPU.

`callgrind` gives 8.02 G instructions for the test. 96% of them are under one call of `v_retry_struct`, and 40% are under `v_probe` in it. The flat profile is the derived rules of engine V: `v_whnf` of `vderive.rs` 11.6%, `v_subst` 15.4%, `mk_neu` 11.7% with its table, `spine_push_args` 3.5% and `mk` 2.9%. So the probe of 19.33.5 stops on its bound, and then engine V does the full computation again with no help from engine G.

The declaration `countermodel` binds the table of the magma with nested `let` terms, which the list notation of the elaborator makes for a long list. The goal is `forall x y : Fin 36, x = y * (y * (x * (y * x)))`, and each product reads the table with `getElem!`. So the check does 1296 pairs, 4 reads for each pair and about 648 steps of the list for each read. This is about 3.4 M list steps, and it agrees with the 3.41 M fires of engine V. Engine V uses about 2300 instructions for each list step. rpylean uses about 400 instructions for each list step, with its compiled machine and its JIT.

A measure build with counters gave the reason why engine G does not run. `v_eq_ground` is reached 3 times. One probe ends in its bounds, and two probes stop on their bounds. For these two, `v_read` gives no term, because it reads more than its bound of 4096 nodes: the value of the table has more than 4096 nodes, `v_read` reads a shared value again at each use, and `v_read` did not read a value with an environment.

A build where `v_read` reads the entries of an environment, keeps the term of each node in the origin memo and has a bound of 2^16 nodes gives the decide term to engine G. Then `magma-list-deep-n36` uses 29.42 G, against 7.85 G before. So engine G uses about 6400 instructions for each list step, and on this test it is slower than engine V. The other tests do not change. This build is not merged. Each engine is far from the cost of rpylean for each step, and the next step is a profile of engine G on this test.

## 19.35 The exact profile of `init` after #363

The sample profiles of 19.34.6 put a sample on the instruction after a cache miss, so a function with many misses gets too many samples. This section uses `callgrind` on server3, which counts each instruction. The build is main after #363, with no PGO. The run is `rulean check --threads 1 --profile v4.35` on `init`, with no `--report`. Valgrind does not run the SHA instructions of the CPU, so the count has the portable `sha256::compress`. The total is 89.00 G, and the count without `sha256` is 41.26 G.

### 19.35.1 The parts

| Part | Count | Share |
|---|---|---|
| `v_eval` and `v_eval_node` | 7.00 G | 17.0% |
| The parse (`fast_line`, `Cur::num`, the hash-cons of the export nodes) | about 6.7 G | 16% |
| `v_mask_at`, `v_agree` and `v_prune_at` | 4.68 G | 11.3% |
| `v_infer` | 2.76 G | 6.7% |
| `mk_neu` | 2.42 G | 5.9% |
| `same_tm` | 2.11 G | 5.1% |
| `push_env` | 2.03 G | 4.9% |
| `app_args` | 1.76 G | 4.3% |
| `Table::put` | 1.22 G | 3.0% |

No function has more than 9.4%. By source file, the bounds checks of the slices (`slice/index.rs`) are 3.46 G (8.4%), and the code of `Vec` (`vec/mod.rs` and `raw_vec/mod.rs`) is 3.45 G (8.4%). These costs are in each hot function, and no function has more than 0.3 G of them. The allocator and the copies of the C library are less than 0.2 G.

### 19.35.2 The push of an environment

The sample profile of 19.34.6 showed most samples of `push_env` on the walk of its table. A measure build with counters gives these counts on `init`, at 8.39 M pushes:

| Count | Value |
|---|---|
| Steps of the walk | 8.44 M (1.006 for each push) |
| Pushes that find their frame in the table | 5.47 M (65%) |
| Mean length of a frame | 4.1 entries |

So the walk has almost no extra step, and the samples were the cache miss of the first slot. `push_env` uses 2.03 G, or about 240 instructions for each push, for the hash of the frame, the probe and, on a miss, the copy of the frame. 19.15.3 and 19.18.2 measured the other designs of the push, and each was slower.

### 19.35.3 Result

The profile is flat, as in 19.15.4 and 19.29.3. The larger parts were each the subject of a measured design: the masks in 19.26, the environment push in 19.15.3 and 19.18.2, the hash of the tables in 19.19.3 and the hash-cons of the parse in 19.27. The rest is the cost of each step in the verified subset, with the bounds checks and the code of `Vec` in each function (19.30).

### 19.35.4 The profile of `std` with PGO

The same count on `std`, with the PGO build of the release, gives 147.70 G in total and 66.03 G without `sha256`. The parts are near the parts of `init`. By function, `v_eval` is 19.96 G, `v_infer` is 9.05 G, `fast_line` is 5.66 G, `same_tm` is 5.03 G, `v_mask_at` is 3.67 G, `Table::put` is 2.04 G and `v_eq` is 2.01 G. PGO puts many small functions into their callers, so these counts are larger than the counts of 19.35.1. By source file, the bounds checks are 6.40 G (9.7%) and the code of `Vec` is 6.53 G (9.9%).

The ratio of `std` to `init` is 1.81 for rulean and 1.65 for official. The parse alone (`--parse-only`, PGO build, `perf stat`) is 7.50 G on `init` and 12.61 G on `std`. In the parse of `std`, `fast_line` is 57.6% of the samples, the SHA thread is 12.2%, the probe of the hash-cons is 10.7% and `intern_name` is 3.4%.

The SHA-256 of the input uses the SHA instructions of the CPU, at about 2.64 instructions for each byte. This is near the minimum of the instructions for one block. The check reads the input a second time to confirm its digest (spec 07, K2), so the digest is about 3.1 G (4%) of `std`. This cost is part of the contract and stays.

## 19.36 PGO trained on `init`

19.18.4 trained the profile on the Arena tarball only, because the tarball does not have `init` and a hosted copy of `init` is one more file to keep. The program `leanexport` of the Lean release makes the export of a module. On server3, `leanexport Init` of the release Lean 4.36.0 for Linux gives a file with the digest `93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba`. This is the same file as the `init` test of the Arena (347,772,063 bytes). The export takes 118 s and 980 MB of memory. So the build can make `init` from an official release, and no file is hosted.

### 19.36.1 The measures

All builds are from the same source, on server3, with `perf stat -e instructions:u`. The perf set is the sum of 44 tests: the 42 perf tests of the Arena on server3, `grind-field-kernel-cancel` and `proj-app-lazy-delta`.

| Training set | `init` | `std` | perf set |
|---|---|---|---|
| Arena tarball (19.18.4) | 41.25 G | 74.68 G | 45.19 G |
| Arena tarball and `init` | 40.67 G (-1.42%) | 73.47 G (-1.63%) | 45.20 G |
| Arena tarball, `init` and `std` | 40.71 G | 73.56 G | 45.32 G |

Each verdict stays the same. With `init`, the profile gives 1.4% on `init` and 1.6% on `std`, and the perf set does not change. With `std` also, each input is slower than with `init` only, so the training set does not have `std`.

The new `scripts/pgo-build.sh` was run on server3 with no variable set. It made the export of `init` with the digest above, and it trained on 239 exports. Its binary gives 40.67 G on `init`, 73.47 G on `std` and 45.20 G on the perf set. This is the same as the second line of the table, within 0.01%, and no perf test changes by more than 1%. The two binaries are not identical, because the counts of the instrumented run change a little from one run to the next. The release workflow makes one profile for each target, so the two builders of the target still get the same binary.

### 19.36.2 The decision

`scripts/pgo-build.sh` adds `init` to the training set on Linux:

- It downloads the release of Lean 4.36.0 for the machine (x86_64 or aarch64) and checks the digest of the file.
- It makes the export with `leanexport Init` and checks the digest of the export against the digest above.
- If a step fails, or on a system that is not Linux, the script writes a message and trains on the tarball only. The variable `RULEAN_PGO_NO_INIT` skips the step.

The Arena builds on Linux, so its entry gets the profile with `init`. The release binaries for macOS and Windows keep the profile of the tarball. The training of a Linux target takes about 3 minutes more, so the timeout of the job profile goes from 30 to 45 minutes.

## 19.37 The session limit is a part of the budget

After 19.36, `std` is 73.47 G and the target is 68.2 G (7.2% more). This section finds where `std` is slower than `init` for each unit of work, and removes the largest cause that is not a hot loop.

### 19.37.1 The measure of each declaration

A measure build (not merged) counts the user instructions of each `add_decl` with `perf_event_open`, and writes the name, the kind, the instructions and the work count of each declaration. All counts are from server3 with one thread and no PGO.

- The sum over the declarations is 34.58 G on `init` and 63.92 G on `std`. The rest is the parse, the SHA-256 and the start.
- The 42,599 declarations of `std` that are not in `init` use 27.81 G: the theorems 25.15 G and the definitions 2.16 G. This is 1,102 instructions for each unit of work, and 950 on `init`.
- By prefix: `Std.Tactic` (the bit blaster of `bv_decide`) 5.81 G, `_private.Std` 4.93 G, `Std.DTreeMap` 4.59 G, `Std.DHashMap` 3.10 G and `Std.Sat` 1.45 G. The 1000 most expensive declarations use 58.6%.
- Some declarations get a single cost of 100 M to 390 M instructions, and the same declaration is cheap in the other run. Examples are `Std.Associative.assoc` (96.6 M on `init`, 62 k on `std`) and `Std.DTreeMap.Internal.Impl.SameKeys.balanced` (196.5 M for 2,409 units of work).

Callgrind of only the 6 largest of these declarations on `std` gives 1.22 G. `VState::reset` uses 432 M, because the reset writes each slot of the tables of the arena and of the memos. The growth of the tables of the arena (`Table::put`, which doubles the table and puts each value again) uses 770 M. The growth happens once for each size, so it is not a loss. The reset is a loss.

### 19.37.2 The cause of the resets

A second measure build writes the cause of each reset of the session. `init` has 1 reset and `std` has 3. Each reset comes from the size of the arena above the session limit (512 MiB). No reset comes from a full arena, a shorter environment or a new `scratch_gen`. The reset itself costs about 127 M instructions. The larger cost is that the next declarations compute again the values and the facts that the reset removed.

### 19.37.3 The trap of the bound of one check

The first test with a session limit of 2048 MiB made `std` slower: 108.4 G and not 86.7 G, with 19,861 declined declarations. The cause is `V_CHECK_BYTES`. It was a bound on the live size of the arena, not on the growth in one check. Above 1024 MiB of arena, each unfold stopped, and engine R checked the declaration. With a limit of 512 MiB, the arena at the start of a check is at most 512 MiB, so a check could grow by at least 512 MiB, and the bound was correct.

Now the bound of a check is the live size at the start of the check plus `V_CHECK_BYTES` (`check_bytes`). The retry of `v_eq_core` and the probe of 19.33 put a lower bound below it, as before. With a limit of 512 MiB, the counts of the new bound are the same as the counts of the old bound (48.06 G and 86.67 G), so this change alone does not change the work.

### 19.37.4 The measures

The instructions of `rulean check --threads 1` with no PGO, on server3:

| Session limit | `init` | `std` | Resets of `init` | Resets of `std` |
|---|---|---|---|---|
| 128 MiB | 51.68 G | 92.40 G | 8 | 15 |
| 256 MiB | 49.55 G | 89.06 G | 3 | 7 |
| 512 MiB (before) | 48.06 G | 86.66 G | 1 | 3 |
| 1024 MiB | 47.14 G | 85.13 G | 0 | 1 |
| 2048 MiB, bound of 19.37.3 | 47.15 G (-1.89%) | 83.97 G (-3.11%) | 0 | 0 |
| 8192 MiB, bound of 19.37.3 | 47.15 G | 83.97 G | 0 | 0 |

Without a reset, `std` does 15.48 M evaluations and not 17.14 M. The RSS goes from 0.95 GB to 1.33 GB on `init`, and from 1.33 GB to 2.35 GB on `std`. The verdicts do not change, and the count of declined declarations stays the same (26 on `init`, 47 and not 48 on `std`).

The perf set (the 44 tests of 19.36.1) gives 51.38 G before and after. Each test changes by less than 0.1%, which is the noise of the start of a run. The tests with the most instructions (`magma-list-pair-n21`, `grind-field-kernel-cancel`, `gf3-matrix-product`) change by less than 0.05%.

### 19.37.5 The decision

The session limit of a checker is `v_session_limit(budget, workers)`: one eighth of the part of the budget of each checker, from 512 MiB (`V_SESSION_BYTES`) to 2048 MiB (`V_SESSION_MAX`). With no budget, the limit is 2048 MiB. The CLI gives the number of workers (`--threads`), and each worker of the check stage gets the limit of the main checker.

- With one thread on a machine of 16 GB, the default budget is 12.8 GB, so the limit is 1.6 GiB. With this budget, `init` and `std` have no reset and give the counts of the 2048 MiB line.
- With 4 threads on the same machine, the limit stays 512 MiB, so the memory of the workers does not grow.
- Engine V still starts a check only when the budget has `V_SESSION_BYTES` free (19.9). So a session larger than 512 MiB does not cause a memory limit error.

The other method is a reset that keeps the memo entries and copies their values to a new arena (a copying collector with the memos as roots). It keeps the RSS lower, but it costs a copy and a change of each handle in the memos. A wrong change gives a wrong fact, so this method has a soundness risk that the limit does not have. It is not used now.

## 19.38 The size of the memos

After 19.37, engine V keeps its memos across the declarations of `std` with no reset. The memos are direct-mapped, so a new entry can remove an old entry at the same slot. With the session kept, more entries are useful, so this section measures the largest size of the eval memo (with the infer memo) and of the equality cache.

### 19.38.1 The measures

The instructions of `rulean check --threads 1` with no PGO, on server3, after 19.37. The name gives the log2 of the largest size of the eval memo and of the equality cache.

| Sizes | `init` | `std` | Evaluations of `std` | RSS of `std` |
|---|---|---|---|---|
| 20 and 18 (before) | 47.15 G | 83.97 G | 15.48 M | 2.35 GB |
| 20 and 20 | 47.10 G | 83.62 G | 15.46 M | 2.35 GB |
| 22 and 18 | 47.09 G | 83.13 G | 14.92 M | 2.56 GB |
| 22 and 20 | 47.04 G (-0.24%) | 82.83 G (-1.35%) | 14.91 M | 2.58 GB |
| 24 and 20 | 48.00 G | 84.03 G | 15.09 M | 3.46 GB |

The verdicts do not change, and the count of declined declarations stays the same (26 on `init`, 47 on `std`).

A larger eval memo removes about 0.57 M evaluations on `std`. A larger equality cache removes about 0.16 M comparisons. With 2^24 entries, the eval memo is 0.9 GB larger, and a lookup misses the cache of the processor more often. Also, the memo grows to 2^24 entries on `init`, and the growth writes each slot. So 24 is slower on both exports.

The perf set (the 44 tests of 19.36.1) gives 51.39 G with the sizes 22 and 20, and 51.38 G before. Each test changes by less than 0.06%. Three runs of `grind-field-kernel-cancel`, which changed by 0.05% in the first run, give 5.8803 G, 5.8802 G and 5.8802 G with the new sizes, and 5.8803 G, 5.8803 G and 5.8802 G before. So the change is the noise of a run, and no test is slower.

### 19.38.2 The decision

The largest size of the eval memo and of the infer memo is 2^22 entries (`EVAL_BITS_MAX`), and the largest size of the equality cache is 2^20 entries (`EQ_BITS_MAX`). The memos start with the same small sizes as before, so a small export does not pay for the larger tables. The RSS of `std` grows by 0.23 GB. The memos grow only when they fill, so the session limit of 19.37 and the budget check of 19.9 do not change.

## 19.39 The growth of the tables

### 19.39.1 The cost

A `callgrind` profile of the check of `std` (`--threads 1`, no PGO, main after #372) gives a flat profile, with no function above 3.3% of the count without `sha256`. But one part of the store code is general for each table: the growth. Each hash-cons table (the values, the environments and the substitutions of engine V, and the tables of the store) starts small and doubles when its load is above its limit. A growth makes a new table, fills each of its slots with the free mark, and puts each value of the old table again.

On `std` the profile gives 130 growths. `Table::with_capacity` under the growths uses 0.98 G, and the puts of the old values (34.9 M puts) use 0.98 G more. So the growth is about 2 G, or 2.7% of the check. The fill was a loop of `push`, which tests the capacity of the `Vec` at each slot and writes 8 bytes. The put of an old value was the general `put`, which tests the epochs and the limit at each value.

### 19.39.2 The change

1. `Table::with_capacity` makes its slots with `vec!` and one copied free slot. This is one loop of plain stores, and the compiler makes it wide.
2. The growth of a table without epochs puts each old value with a walk on the plain slots, and it does not test the limit. The old load was at most 7/8 of the old slots, so the count is below the limit of the new table, and no put makes the table grow again. A table with epochs uses `put_new` as before.

The tables, the handles and the order of the values in each walk do not change, so the store, the report and each verdict are the same.

### 19.39.3 The measures

The instructions of `rulean check --threads 1` on server3, with no report:

| Run | Before | After |
|---|---|---|
| `init`, parse only | 6.587 G | 6.457 G |
| `std`, parse only | 11.156 G | 10.898 G |
| `init`, check | 42.097 G | 40.953 G (-2.72%) |
| `std`, check | 74.492 G | 72.207 G (-3.07%) |
| perf set, check | 51.07 G | 50.02 G (-2.07%) |
| `init`, check, PGO build | 38.71 G | 37.55 G (-3.00%) |
| `std`, check, PGO build | 68.47 G | 66.15 G (-3.39%) |
| perf set, check, PGO build | 45.06 G | 43.98 G (-2.40%) |

Each of the 44 tests of the perf set is faster, from -0.56% (`identical-nesting`) to -6.46% (`grind-field-kernel-cancel`), and the verdicts do not change.

With the PGO build, `init` and `std` are now below one tenth of the official kernel (spec 18.5): 37.55 G against 41.3 G, and 66.15 G against 68.2 G. The perf set (43.98 G) is below each target of 18.5. The targets of one tenth of nanoda (23.7 G for `init` and 36.4 G for `std`) are not met yet.
