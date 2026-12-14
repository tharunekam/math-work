# Exact row 687: bounded full-cursor producer

Session `sess-20261214-0559-941d`, claim `750055679c04f202218907f2693c43ee73815c13`.

Status: **prepared; real cursor generation and Lean proof acceptance are pending**. This packet preserves original ordinary-table index 32, base 3637, search exponent 53 and the complete original certificate at `61fa3e91347285df3e135ed9ecc204f34b9a0f56:lemmas/E1052H3Ced9/remaining/CellOrdinary3637.lean`. Its 1109-byte source is Git blob `99b2bade51069c63155d7e3411b8fa007f0ac183`, SHA256 `46c88f391a78a4caba86991153f118e2be88dea4f5e99f6e222f8d6982f930ce`.

## Preserved method

The producer is a parameter-only adaptation of the accepted Row670 dynamic full-cursor fuel16 method at `5732d97fd5463804768652620e7d268d449ce79e`, verified in run49234657136/source598ea4c30af3fa75dfcb48167b0207405cd1202b. The original Witeg/d425/324f/ced9 authorship, unchanged f2f3 residual/cache interfaces and session7a76's segmentation method remain credited.

The fixed original initial state is `[(55, some ⟨2048, [31,223,607], Fraction.one⟩)]`. Every pending depth, optional state, lower bound, ordered tag, raw rational numerator/denominator and remaining instruction code is retained. Generation continues until the pending worklist empties, then demands exactly `([],0)`; zero-code tail actions are preserved. A 512-segment bound fails closed. The original cutoff is 2^47 = 140737488355328. The 797 encoded actions imply at least 50 fuel16 segments; the actual count comes only from genuine generation.

## Generation ABI

Stage the first three `input-bindings.json` entries at their exact `destination` paths under a new isolated project. Compile them in order with the pinned Lean4.33.1 toolchain and retain their complete object families. The original cell copy is a reference and must not rerun the historical monolithic kernel-memory failure.

From that project, with LEAN_PATH pointing to it, run:

```text
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true -M3500 --run GenerateRow687.lean
python3 generate_modules.py --cursors ABS_PROJECT/row687-cursors.json --output EMPTY_GENERATED_DIR
```

The generator writes `row687-cursors.json` in its current working directory. Python must preserve arbitrary-size integer numerals and the original JSON bytes. The emitter retains the accepted Row670 manifest/text-export schema and writes `row687-generated-manifest.json`, `row687-generated-texts.json`, Cursors, contiguous SegmentNN modules and Final. All outputs remain explicitly unverified until the actual proof gate passes.

Final exposes `E1052Session941d.Row687.{position,accepted,closed}` and the original compatibility triple `E1052H3Ced9.Remaining.Ordinary3637.{position,accepted,closed}`. It preserves the exact ordinary-table equality, original packed Boolean test and semantic closure. The separately authored `lemmas/E1052Session941d/Row687/Literal.lean` at26e1e0156625386ef217452318b32a7ab9f6e82f must be appended to the source graph; this emitter never creates or edits that independent contract. Audit the three original aliases and the three `E1052Session941d.Row687Literal.*_literal` guards in addition to all existing helper/segment/final targets. Ordinary compilations are silent.

For N actual segments, the complete source graph has N+6 modules, 2N+15 commands and N+26 named axiom targets under the unchanged accepted verifier. Preserve its one-thread, strict synchronous trust0/warnings-as-errors, 3500 MiB sampled-group RSS/heap and 300-second proof-command gates. Re-read every frozen source at the published immutable commit before verification; generation objects are not proof evidence.

## Completed producer preflight

Native Python 3.12.16 passed 13 focused source/CLI/data-boundary checks for this producer. Synthetic data exercised emission, exact signature and content-binding paths; seven malformed fixtures were rejected before output creation. Those temporary synthetic sources were deleted, were never compiled by Lean and are not committed. The independently authored Literal types match the immutable original source. See `review/native-producer-preflight.json`. These checks establish producer behavior only; they do not accept any mathematical transition.

## Existing semantic closure is preserved

Session `sess-20261208-2219-d425` already supplied `WitegRow3637.rejected : (WitegForest.searchMode 3637 53 .ordinary).unresolved = 0`. Its historical receipt records 82 passing commands. The 55,971-byte source archive was independently authenticated against Git blob `7a8497a0731a6238853d49f087ad802ceedf1e45` and SHA256 `18d4e9e6c6bd8829475bfaaab7302686fc0e8172401bae874fadb3f0d7e3ef44`. Its 80 Lean sources contain the semantic witness, with no original packed-certificate or WitegNumericInstructions test witness. The new scope therefore completes the exact original packet position/Boolean-acceptance contract; it makes no novelty or new-row-count claim for the existing semantic closure. No old historical Lean route is rerun. Full comparison is in `review/historical3637-comparison.json`.

The registered assembly also offers a semantic `ClosedAt` route. Reusing the historical witness there requires checking its exact foundational definitions against the assembly; this packet makes no such compatibility claim and never substitutes declarations merely because their printed names match.
