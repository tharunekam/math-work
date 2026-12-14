# Exact row671 generation and proof plan

This scope is ordinary packet row671, base6761, ordinary-table index136, exponent53. Session `sess-20261214-0559-941d` owns it through claim `6e116b03ea19563757c6d2bceb3fbc8731ad5492`. Only the dedicated Row671 proof and evidence prefixes belong to this implementation; whole-H3 assembly and publication stay with their current owner.

The original source is `61fa3e91347285df3e135ed9ecc204f34b9a0f56:lemmas/E1052H3Ced9/remaining/CellOrdinary6761.lean`, blob `9e6da6995fd1d7f714b7928c81bb59d20c5c5328`. Its full certificate is unchanged. An independent JavaScript textual-table/BigInt audit confirmed that both original ordinary tables have849 entries and index136 pairs base6761 with this exact certificate. It decodes to776 encoded base9 instructions:34 opcode0,169 opcode1 and573 opcode8. Its original cutoff is2^44=17592186044416. These are data checks, not Lean proof acceptance.

## Exact generation ABI

Materialize the following frozen input copies into a fresh isolated Init-only build root. Verify each size, SHA256 and Git blob against `input-bindings.json` before use.

| Stored input | Materialized path |
|---|---|
| inputs/PureNumericDefault.lean | PureNumericDefault.lean |
| inputs/Composition.lean | lemmas/H3ResidualF2f3/Composition.lean |
| inputs/Adapter.lean | lemmas/H3SegmentedF2f3/Adapter.lean |
| inputs/CellOrdinary6761.lean | Provenance/type reference only; do not compile the old whole-cell decision |

Use the pinned Lean4.33.1 compiler/release in the bindings. Compile the three dependency modules in table order with the established strict synchronous flags. Preserve their complete object families, including any generated private/server/IR files. Set `LEAN_PATH` to the isolated build root. Copy `generation/GenerateRow671.lean` to that root and run from there:

```text
lean -j1 -DElab.async=false -DwarningAsError=true --run GenerateRow671.lean
```

This writes `row671-cursors.json` in the current working directory. It calls the unchanged original `cachedAdvance` at fuel32, preserving every pending depth, optional state, lower bound, ordered tag list, raw rational numerator/denominator, and residual instruction code. It requires26 full cursors across25 segments and an exact final cursor `([],0)`. The segment estimate must pass this runtime terminal check; no successful generation is claimed in this checkpoint.

Invoke the emitter as follows, using a new output directory:

```text
python3 generation/generate_modules.py --cursors ABS_BUILD_ROOT/row671-cursors.json --output-root ABS_BUILD_ROOT/generated
```

The emitter reads arbitrary-size Python integers and verifies the exact packet metadata, original initial state `[(55, some ⟨2048,[31,223,607],1⟩)]`, all instruction-code suffixes, and the exact empty terminal cursor. The fixed seed tag607 is preserved; it is unrelated to manifest row671. Do not parse the cursor JSON with ordinary JavaScript numbers: the initial expanded instruction code has741 decimal digits.

The output consists of28 candidate Lean modules under `generated/lemmas/E1052Session941d/Row671/`: Cursors, Segment00 through Segment24, Final, and Contract. `generated/row671-generated-manifest.json` binds their bytes/hashes and the full cursor input. Preserve the generator stdout, raw cursor JSON and manifest along with every verification receipt.

## Proof contract

Each segment proves a complete `checkSegment ... cursor_i cursor_(i+1) = true` equality by `decide +kernel`; no truncated pending work is accepted. The unchanged f2f3 residual theorem composes these equalities. Final recovers the original table position, literal Boolean `test .ordinary 6761 ORIGINAL_CERTIFICATE = true`, and semantic `(searchMode 6761 53 .ordinary).unresolved = 0`.

Final exposes the Row671 helper namespace and exact compatibility names `E1052H3Ced9.Remaining.Ordinary6761.position/accepted/closed`. Contract independently states all six literal types as named guard theorems with root-qualified original definitions and `autoImplicit false`. Its ordinary compilation emits no `#check` or `#print` output; the separate axiom audit inspects all targets. No original assumption, cutoff, certificate, depth or conclusion is changed.

## Current status and next gate

Generation and Lean execution are pending. The native execution service was offline: the requested Python syntax/data check was rejected with HTTP502 before process creation. No Python or Lean success is inferred from that transport failure. The JavaScript data audit and source/input bindings are complete.

Run the frozen generation, then the established Row607 strict compiler/kernel/type/axiom verifier on the frozen generated sources. Retain the original one-thread,300-second and3500MiB measured-peak acceptance gates. A failing segment should be preserved with its exact full-cursor goal and receipts. The original monolithic memory-exhausted decision remains a recorded dead end.

Original Witeg, d425, ced9 and credited numerical/mathematical authorship is preserved verbatim in the input copies. Residual/cache composition is f2f3's work; the fuel32 literal-segmentation method is session7a76's Row607 construction. This checkpoint adds only the session941d row671 adaptation and makes no finite-row, H3, upstream or leaderboard acceptance claim.
