# Weighted V4 — staged normalization of the observed residual

**Uncompiled full-module candidate.** This revision changes one 212-byte tactic
block to a 316-byte block inside `cross_formula_eq`. Every other source byte is
identical to V3. All eleven statements/reports, public definitions, 66 gates,
903 ordered clauses, other ten proofs, local row lemmas, imports and options
remain unchanged.

The source is 85,202 bytes, SHA-256
`fa54ee2fdae0f1dd873ed71444dd7fd26ae4573cc3d3222b1b5fb96719f6e628`.
The exact V3 basis is 85,098 bytes, SHA-256
`2a0935acf91684858fbb2c325afa2757e48f5cb6b46ba7703b916281ef6cf1e9`.

## Actual failure

Full V3 run **47286988679**, commit
`14c3bb0c2165e2e320a59a52ae65af3c6d85ffa4`, failed with exactly one compiler
error at line 1416, column 43: `rfl` could not prove the remaining equality.
The module exited with code 1 after approximately 36.634 seconds under its
300-second cap. All recorded memory-event counters were zero. Its five
dependencies passed 54 reports; no weighted module acceptance is recorded.

The complete actual residual retains `List.foldr` over the concatenation of
six literal gate lists. Inside its function, `Gate.formula` has become a match
on an abstract gate, with `Array.map` behind the resulting clause projection.
That shape prevents the intended `Array.toList_map` rewrite from seeing the
individual concrete gates. The actual failure therefore identifies a tactic
normalization gap, distinct from the earlier V2 OOM and Prefix C timeout.

The raw receipt is 38,265 bytes, SHA-256
`991cd79a99f119dad2b695eb5d03c6aa58ce6407621841e5daf94b500eb18400`.
The independently verified artifact-integrity report is 11,185 bytes, SHA-256
`05f18fe4a04b2fdd32946c53e4cf663f3fc1fba03e77d9198682a9835ba70363`.
Integrity passed; the helper result remains false. Historical V3 source,
reviews and receipts remain unchanged.

## Exact repair

After the unchanged `append_rows` and `assemble_rows` rewrites, the candidate
runs three explicit simplification stages:

1. Expand the six gate levels and normalize their concatenation with
   `List.cons_append` and `List.nil_append`.
2. Expose individual gates with `List.foldr_cons` and `List.foldr_nil`.
3. Expand the concrete gate instances and signed substitutions, apply
   `Array.toList_map`, then finish the row equality by ordinary reflexivity.

The final CNF reconstruction using `Array.toList_inj` is unchanged. The complete
proof body grows from 1,102 to 1,206 bytes. No helper declaration, new axiom,
native decision, data copy inside the proof, or extra hypothesis is introduced.
`source.diff` and `PROOF_BODY.txt` preserve the exact reviewed change.

The cached pinned Array source directly supplies usage evidence for
`List.foldr_cons`, `List.nil_append` and the row-map interface. Existing workspace
proof sources separately show `List.cons_append` and `List.foldr_nil` usage.
Those usage examples are distinguished from a new core-source fetch or actual
elaboration of this candidate; no network request was made.

The focused independent review is `WEIGHTED-NETWORK-V4-SOURCE-REVIEW.json`,
9,498 bytes, SHA-256
`5f6f6e696c9213ada34b253da65d5be77c872a54c6ada92fa008cfcd0d494f42`.
It read the genuine residual and exact staged block, found no concrete blocker,
and requested no source changes. It makes no kernel or performance claim.

## Required acceptance

The complete requirement remains **six modules / 65 reports**, including all
**eleven weighted reports** and the same accepted five-module / 54-report signed
dependencies. Limits remain **300 seconds** for Weighted, **1,320 + 180 seconds**
globally and **6g** memory. The earlier successful A/B diagnostic copies provide
no replacement credit toward full-module acceptance.

The mathematical scope remains the first cross counter: 69 input occurrences,
66 gates, 896 gate clauses and seven target-three units. Actual V4 compilation,
allowed-axiom reports and resource behavior remain unresolved. No complete
target proof, official check, publication readiness or lease action is claimed.

## Check-only reconstruction

Run `python -B prepare_v4.py`. It reconstructs the exact source from the frozen
V3 basis and replacement body; verifies that the only textual delta is the
212-to-316-byte block; checks all statements, reports and saved data; binds the
actual failure, independent review and cached evidence; and protects all input
bytes. Its guard rejects file writes, subprocesses and network access. Once
sealed, it also checks the final manifest. It does not run Lean or regenerate
historical packets, and the packet contains no ZIP copies.
