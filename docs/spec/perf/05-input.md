# 05. Read and parse

The Arena gives each kernel an NDJSON export, and it counts the parse. So the parse of NDJSON is part of each external target. The `.rlb` format of spec 07.2 does not help on the Arena, because the Arena does not give a `.rlb` file. This section makes the parse of NDJSON fast. The rules of spec 07.1 for a valid export do not change: each line that the fast path cannot read goes to the general parser.

## 05.1 The cost today

From 03.2 and 03.3, on Init:

- 28.1 G instructions for 348 MB and 6.5 M lines. This is 81 instructions for each byte.
- 49.7% is the general JSON scan: each object is scanned key by key, each key is found in a table of keys (`keys::code`), and each value is skipped and then read again.
- 30.5% is the probe of the intern table.
- SHA-256 is 2.4%. It already uses the SHA instructions of the CPU.

## 05.2 Budget

The budget for Init is 4.0 G for the parse and the intern, and 0.5 G for the read and the hash (04.10). This is about 11.5 instructions for each byte, and about 620 for each line. The budget for Mathlib (5.9 GB) is then about 71 G for the parse and about 30 G for the intern [U].

## 05.3 Template fast path

Each line of lean4export has one of a small number of forms. The keys are in alphabetical order, and each kind has a fixed layout (03.3). For example:

```
{"app":{"arg":1,"fn":7},"ie":8}
{"ie":40,"lam":{"binderInfo":"default","body":39,"name":12,"type":37}}
{"in":1,"str":{"pre":0,"str":"Subtype"}}
{"in":9,"num":{"i":0,"pre":8}}
{"const":{"name":1,"us":[1]},"ie":9}
```

The fast path is:

1. Compare the first bytes of the line with the fixed prefix of each form. The first two to eight bytes select the form: `{"app":{"arg":` selects `app`, `{"ie":` selects a binder or a `let`, and so on.
2. Read each number with a loop over the digits. Then compare the bytes between the numbers with the fixed text of the form, for example `,"fn":`.
3. If each fixed text matches and the line ends at `}`, the line is read. If a byte does not match, the general parser reads the line from the start. So the fast path never accepts a line that the general parser rejects, and it gives the same result on each line that it accepts.

The forms of the fast path are `app`, `lam`, `forallE`, `letE`, `bvar`, `sort`, `const`, `str` (name), `num` (name), `succ`, `max`, `imax`, `param` (level), `natVal`, `strVal` and `proj`. The declarations and the inductive types stay in the general parser. They are less than 1% of the lines.

Strings use the fast path only when they have no escape. A string with a backslash goes to the general parser.

A test reads each line of the corpus of spec 11 with the two parsers and compares the results. A fuzz target compares the two parsers on random lines.

A line that must grow an index table goes to the general parser too. The general parser checks the memory budget after the store call, and the store call changes the size of the store. So the fast path cannot do the same check before the call. This occurs about 50 times on Init, once for each doubling of one of the three tables.

Result on Init, on 2026-11-26 (`rulean check --parse-only`, macOS, `/usr/bin/time -l`): 27.97 G instructions and 9.03 G cycles before, 10.85 G instructions and 5.27 G cycles with the fast path. The counts of nodes, names and levels do not change.

The digit loop reads a slice of at most 19 bytes with a local index, and it computes `10 * v` with two shifts. The release build has overflow checks, so a multiply has a check and a branch, and the shifts have only the check of the add. With this loop, Init uses 10.50 G instructions (the smallest of three runs).

The compare of a fixed text reads 8 bytes of the line as one word and compares it with 8 bytes of the text. Each fixed text is a constant at its call, so after inlining the words of the text are constants too. With this compare and the room in the table of 05.5, Init uses 8.86 G instructions (the smallest of three runs).

A number of at most 7 digits is read from one word of 8 bytes, if the line has 8 bytes from the start of the number. Masks find the bytes that are not digits, three compares find the count of the digits, and three products combine the digits two, four and then eight at a time. Each product stays below 2^64, so the overflow checks of the release build do not stop the read, and the read has no wrapping arithmetic. A number with more digits, or near the end of the line, uses the loop. A unit test compares the two reads. With the word read, Init uses 7.84 G instructions and 4.55 G cycles (the smallest of three runs on a loaded machine). This meets the exit of M8 (07.1).

## 05.4 Ids

The id of each kind (`ie`, `in`, `il`) goes up by one from line to line in each export that we know. The index from an export id to a store handle (`Index` in `ndjson.rs`) stays an array. The fast path adds one check: if the id is the next id, the handle goes at the end of the array, with no check of the array length. An id that is not the next id uses the general path, which is valid for each order.

The check of the next id comes first in the fast path. On Init this gives no change that is larger than the noise of the measure (8.84 G and 8.86 G instructions), because the compiler already made the old check short. So the ids need nothing more.

## 05.5 Intern on input

The input nodes are already shared by lean4export: two equal nodes have one id in most cases [U]. The parse still interns each node, because the store needs one handle for each distinct term (spec 04.2).

The report has the counts of the walks of the expression tables (`probes` in the JSON report). On Init, on 2026-11-26:

| Run | Walks | Slots read | Full compares | Hits |
|---|---|---|---|---|
| `rulean check --engine R` | 218683678 | 253078632 | 113477406 | 110761375 |

So a walk reads 1.16 slots on average, and only 2.7 M full compares do not find the node. The table does not cluster, and equal hashes are rare. The probe is in the time profile of 03.3 because each walk reads a random slot of a large table, and this read often misses the cache. The Arena counts instructions, not cycles. So a change of the table does not give a large gain on the Arena measure. The instructions of the parse are in the scan of JSON (05.3). The parse of Init uses 27.97 G instructions and 9.03 G cycles, which is 3.1 instructions in each cycle.

A change of the table is still useful for the wall time (G5). The candidates are a prefetch of the slot for the next line, and nodes of one kind in one array of 8 or 12 bytes. These are not in M8.

The table of the frozen expressions doubles when it is half full, and each doubling puts each node in the table again. On Init the table doubles 20 times, and the doublings and the fills of the new tables use about 0.6 G in the profile of the parse. So before the parse, `rulean check` estimates the count of the nodes from the size of the file, at 64 bytes for each node (Init has about 57), and makes the table that large (`Store::reserve_exprs`). The estimate is a little low for an export like Init, so the table has the same size at the end as with no estimate. The call does nothing if the estimate puts the store over its memory budget. With the estimate, Init uses 9.69 G instructions (the smallest of three runs), and the bytes of the store do not change.

## 05.6 Read and hash

The file is read with `mmap` when the OS allows it, and with one `read` into one buffer if not. SHA-256 runs on the same buffer in one pass. On Init the read and the hash use about 0.7 G (4.2% and 2.4% of 28.1 G). They can overlap with the parse on a second thread. This does not reduce the instructions. It reduces the wall time (G5).

## 05.7 Threads

Kontroli found that a parallel parse with channels did not help (02.7). A parse on more than one thread needs a split of the input at a line boundary and a merge of the handles, and the lines refer to earlier lines. So the parse stays on one thread. The check starts when the first declaration is read, on the other threads (spec 08.3). This gives the wall time without a parallel parse.

## 05.8 What does not change

- The rules of spec 07.1: each error that the general parser finds, the fast path also finds, because the fast path gives each line that it does not fully match to the general parser.
- The limits of spec 05.11 and 12.
- The `.rlb` format. It stays a cache for local use.

## 05.9 Block parse

The profile of 2026-12-01 put the parse of Init (`rulean check --parse-only`) at 8.67 G instructions. We removed one part of the parse at a time (an ablation) to find the cost of each part:

| Part | Instructions |
|---|---|
| Read, SHA-256 and start | 1.08 G |
| The loop over the lines (find the newline, call the parser) | 0.86 G |
| The fast path scan of all lines | 2.47 G |
| The intern of an `app` node | 1.0 G |
| The intern of a binder node | 0.5 G |
| The general path | about 0 |
| Not attributed (cache misses, the index of 05.4) | about 2.5 G |

The loop over the lines read each byte of each line two times: one time to find the newline, and one time in the fast path scan. The block parse removes the first read. `Stream::block` gets all the whole lines of the 1 MiB read buffer in one call. The fast path scans a line from its start, and a matched form ends at a newline, because the forms of 05.3 have no newline. So the fast path gives the end of the line, and the next line starts after it. A line that the fast path does not match goes to the general parser, and only then a word search finds the newline. The general parser gets the same bytes as before, so the rules of 05.8 do not change.

The theorem tier (spec perf/20.5) skips lines by line number, so a check with a plan keeps the loop over the lines. A file below `TIER_MIN_BYTES` has no plan, and this includes Init and Std.

The tests of `rulean-format` compare the block parse with `parse_export` on each test input and on each input with one changed byte, a newline and a carriage return included. The result, the memory and the interns must be equal.

| Run | Before | Block parse |
|---|---|---|
| Init, parse only | 8.67 G | 7.50 G |
| Std, parse only | 14.44 G | 12.64 G |
| Init, check | 48.36 G | 47.70 G |
| Std, check | 88.26 G | 87.10 G |
| Perf set, check | 106.85 G | 107.33 G |

The perf set has small files, so the parse is a small part of it, and the change of 0.48 G is in the noise of `gf3-matrix-product` (+0.42 G). The verdicts do not change.

## 05.10 The app line and its intern

After 05.9 and the changes of spec 19, the parse of Init (`rulean check --threads 1 --parse-only`) used 8.74 G instructions, and the parse of Std used 14.61 G. A callgrind profile of the main thread on Init gave these costs:

| Part | Instructions |
|---|---|
| `Cur::num`, about 20 M calls | 1.64 G |
| `fast_line` without its calls | 1.04 G |
| `mk_app_once`, 5.23 M calls (368 for each call) | 1.92 G |
| The general path of the declarations | 0.56 G |
| The byte loops at the end of the fixed texts | 0.25 G |

Of the 1.92 G of `mk_app_once`, the walk was 0.73 G, the general table code was 0.35 G, `push_node` was 0.6 G and `Table::put` was 0.26 G. So most of the cost of the parse was in code that is general for each kind of node and each state of the store, but most lines are `app` lines on a store with no base and with no epochs.

The parse now has these changes:

1. `app_words` reads an `app` line with words of 8 bytes only. It compares the fixed texts `{"app":{"arg":`, `,"fn":`, `},"ie":` and `}` and the newline as masked words, and it reads each of the three numbers from one word with `word_num`. `word_num` finds the bytes that are not digits with masks, gets the count of the digits from one product, and combines the digits two, four and then eight at a time. Each product is a `u128` product that is cut to 64 bits, so the overflow checks of the release build do not stop it. A line with a number of more than 7 digits, a number with a leading zero, or less than 56 bytes after its start goes to the cursor path, which is not changed. A unit test makes 9^3 lines from numbers such as `0`, `01`, `1234567`, `12345678` and `x`, also with one changed byte, and it compares the two paths on each line.
2. `Cur::num` uses `word_num` when the line has 8 bytes from the start of the number. `Cur::lit` compares masked words when the line has 8 bytes after the text, and it is always inlined, so the words of each text are constants.
3. `Store::mk_app_parse` is `mk_app_once` with a short path. The short path is for a store with no base and with new nodes in the frozen tier, when the two fields are frozen, the table has no epochs, the next node does not make the table grow or cross a load of 1/2, and the table is not dense. In this state `fit_frozen_table` and `grow_over_budget` do nothing, so the short path does not call them. The walk (`probe_app`) reads only the hash and the value of a slot, and a slot with the value `Raw::MAX` is free. The new node goes into the arrays and into the table with `Table::put_plain`, without the general `push_node` and `Table::put`. The walk visits the same slots and adds the same counts to the probe statistics, so the handles, the store and the report do not change.

We measured the changes in two steps on server3 (`instructions:u`, all threads). Step 1 is changes 1 and 3 with the old `Cur::lit` and the general `push_node`. Step 2 adds the inlined `Cur::lit` and the direct insert.

| Run | Before | Step 1 | Step 2 |
|---|---|---|---|
| Init, parse only | 8.74 G | 8.03 G | 7.01 G (-19.8%) |
| Std, parse only | 14.61 G | 13.81 G | 11.91 G (-18.5%) |
| Init, check | 47.04 G | 46.16 G | 45.14 G (-4.05%) |
| Std, check | 82.83 G | 81.76 G | 79.86 G (-3.59%) |
| Perf set, check | 51.39 G | 51.36 G | 51.15 G (-0.46%) |

Step 1 made 13 small files of the perf set slower, for example `shift-cascade` (+7.55%), because `Cur::lit` was not inlined and it made the words of each text one byte at a time. Step 2 makes each file of the perf set faster, so only step 2 is merged. After step 2, `mk_app_parse` uses 188 instructions for each `app` line, and the verdicts do not change.

The next costs of the parse of Init are `word_num` (about 0.86 G, about 50 instructions for each number), the rest of `mk_app_parse` (about 0.98 G) and the general path of the declarations (about 0.56 G).

## 05.11 The loop of the lines and the binder intern

After 05.10, two more costs of the parse were general code on the path of the usual line:

- `Stream::block` made the result of each line (`Result<Option<Decl>, Error>`) and gave it to `Stream::take`. On Init the loop and `take` used about 0.55 G, about 85 instructions for each line, but nearly each line gives `Ok(None)`, and `take` does nothing with it.
- A `lam` or `forallE` line used `mk_lam` or `mk_pi`, so its intern went through `intern_expr`, the general `probe` and `push_node`. On Init this was about 290 instructions for each of the 834,000 binder lines.

The parse now has these changes:

1. `Parser::line_at` is two parts. `line_start` counts the line and gives it to the fast path. `line_end` does the rest. `Stream::block` calls `line_start`, and if the fast path read the line, the store is not full and the line has no fault, the next line starts after `fast_end`. This is the case where `line_at` gives `Ok(None)`. In each other case `block` calls `line_end` and `take` as before, so the result does not change.
2. `Store::mk_binder_parse` is `mk_lam` or `mk_pi` with the short path of `mk_app_parse`. The state test of the two short paths is one function, `parse_short`. The walk (`probe_binder`) reads the plain slots of the table, and a node of the kind has no blocks, so a slot of the node has the code of the kind. The new node goes into the arrays and into the table directly. The hash and the side record are the same as in `binder_side`.

The measures are on server3 (`instructions:u`, all threads). These checks do not write a report, so they are lower than the checks of 05.10, which wrote one.

| Run | Before | Change 1 | Changes 1 and 2 |
|---|---|---|---|
| Init, parse only | 7.01 G | 6.72 G | 6.59 G (-6.1%) |
| Std, parse only | 11.91 G | 11.43 G | 11.16 G (-6.3%) |
| Init, check | 42.55 G | 42.25 G (-0.70%) | 42.10 G (-1.07%) |
| Std, check | 75.30 G | 74.82 G (-0.64%) | 74.49 G (-1.07%) |

Each change alone is less than 1% of the check. They are one step, because both remove the general code from the path of the usual line of 05.10, and the step together gives 1.07% on Init and on Std. The perf set goes from 51.15 G to 51.07 G (-0.15%), no file of the perf set is slower by more than 0.2%, and the verdicts do not change.

## 05.12 The declaration lines (measured, not merged)

After 05.11, a callgrind profile of the parse of Std showed that `Parser::record` used 1.007 G for its 101,251 calls, about 9,900 instructions for each call. Nearly each call is a `thm`, `def` or `opaque` line, and these lines went through the general JSON scanner. Lean4export writes these lines with the keys in a fixed order, so they have fixed forms such as `{"thm":{"all":[N],"levelParams":[..],"name":N,"type":N,"value":N}}`.

We made a test change. `Parser::fast_decl` reads the three forms with `Cur`, as the fast path of 05.3 reads the lines of the tables. A line that is not in a fixed form, for example a line with the keys in a different order, an extra key or a number with a leading zero, goes to the general scanner, which is not changed. A `thm` value can be the mark of a skipped value line (spec 20.5), and the type and the value of a `def` or an `opaque` cannot. The tests compare the two paths on 7 declaration lines of each form and on 22 changed lines.

With the change, `record` used 0.298 G on Std. The measures are on server3 (`instructions:u`, all threads, `--threads 1`, no report):

| Run | Before | After |
|---|---|---|
| Init, parse only | 6.587 G | 6.187 G |
| Std, parse only | 11.156 G | 10.449 G |
| Init, check | 42.097 G | 41.697 G (-0.95%) |
| Std, check | 74.492 G | 73.784 G (-0.95%) |
| Init, check, PGO build | 38.71 G | 38.44 G (-0.69%) |
| Std, check, PGO build | 68.47 G | 67.99 G (-0.70%) |
| Perf set, check, PGO build | 45.06 G | 45.02 G |

No file of the perf set is slower, and the verdicts do not change. But the step gives less than 1% of the check on each measure, so it is not merged (the rule of milestone M14). The code stays on the branch `perf/decl-words`.

The parse is now a small part of the check. Without the digest thread, the parse of Std uses about 7 G of the 74 G of the check, and `Cur::num` already reads a number from one word with `word_num`. So a step of 1% or more must come from the engines and not from the parse. The PGO measure of Std (68.47 G) is 0.4% above the target of 68.2 G, and we look for this step in the engines (spec 19).
