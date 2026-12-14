# Exact original row646 segmented proof

Session: `sess-20261214-0603-7a76`. Claim: `519eaa088665e27a823dc4f9ac9895ecec625d18`. Author scope: original manifest row646 only, `sixHoles6553`, table position 20. All remote mutations are handled by the parent session.

Current revision: only the concretely failed segment 17 is split into two fuel-16 transitions. All 21 original cursor definitions are unchanged. The revised source binding is `row646-split17-manifest.json`; the original failed run and candidate manifests are preserved.

Development result: the repair run completed with exit 0 and clean compilation streams for every new module and final assembly. Together with the authenticated unchanged successful sources from the failed first run, all 28 dependency/candidate sources have now compiled strictly. The source freeze is recorded in `source-freeze.json`. Canonical fresh compilation, literal-contract checking, native replay, and named axiom audit remain separate pending gates.

## Sources and theorem contract

Original source is `tharunekam/math-work@61fa3e91347285df3e135ed9ecc204f34b9a0f56:lemmas/E1052H3Ced9/remaining/CellSixHoles6553.lean`, Git blob `7f8ee95b8059327c48582565daaaabd33346e47a`, SHA256 `b9dcf67c62c93a2b03821bd0b69355979b8b1d55c25c7da9d7cd581d08f81333`. The source is preserved under `original/`, and original manifest/source metadata is in `original-metadata.json`.

The new proof module is `lemmas.E1052Session7a76.Row646.Final`, namespace `E1052Session7a76.Row646`. Its `position`, `accepted`, and `closed` theorem statements match the original source exactly, without additional hypotheses. The proof closes `(searchMode 6553 53 .sixHoles).unresolved = 0` through acceptance of the exact original packed certificate. The independent literal contract is maintained by the separate reviewer under `review/Row646Contract.lean`.

## Construction

The unchanged original code has 619 actions: 55 digit 0, 223 digit 1, 341 digit 8. Its cutoff is `2^56 = 72057594037927936`. The original initial depth is 55, with lower 2048, tags `[31, 223, 607]`, and fraction `1/1`; the cutoff exponent does not change the initial depth.

The original 20 segments retained every pending child, depth, state field, and remaining code. The revised primitive fuel plan is `[32] × 17 ++ [16, 16] ++ [32, 32]`. A separate `cursor17mid` definition contains the complete 16-state frontier and remaining code after 560 actions. `Segment17A` and `Segment17B` check the two shorter transitions; `Segment17` composes their exact residual equalities. Final assembly uses that equality directly at the same original link. The final segment consumes 11 actions and returns exactly `([], 0)`; unused fuel is valid because the original residual interface stops on an empty pending list.

The revised candidate has 25 modules: the original `Cursors`, `Segment00` through `Segment19`, and `Final`, plus `Midpoint17`, `Segment17A`, and `Segment17B`. Every primitive transition and the initial/cutoff/table facts use `decide +kernel`. The original packed-test and search soundness theorems are unchanged. Only the old `Segment17` and `Final` sources were modified; their prior bytes are preserved under `repair17/original` and at remote candidate commit `084e604b6df703548e387a6c533425f8db8548c4`.

`GenerateRow646.lean` and `generate_modules.py` are untrusted data producers, outside the proof import closure. All three dependencies are byte-identical to the previously verified row607 inputs: `PureNumericDefault.lean`, `lemmas/H3ResidualF2f3/Composition.lean`, and `lemmas/H3SegmentedF2f3/Adapter.lean`. Preserve their existing authorship and all original search/certificate credits.

## Frozen source bindings

Current `row646-split17-manifest.json` SHA256: `de2b585b67753e4320eb093ef5da004bc6cc8e73d610480761209f0c04a4d456`.

Full midpoint data `row646-midpoint17.json` SHA256: `4dad91f757ea30a083f2a55a0eea5638043b883f900f4c57487554ca840b69ef`.

The following two manifests preserve the earlier, unsplit candidate. They must not be mistaken for the current source binding.

`row646-generated-manifest.json` SHA256: `ef171bd41759ecd878c4d88d42147d8925740eab77aec5974eebdfe80e5d3950`.

`candidate-source-manifest.json` SHA256: `d0b06425713e2fa704d9424947decacc288ad0ec28f588a001a8fed15438fb4c`.

The earlier 22 candidate source files totaled 73,331 bytes. The revised 25 candidate files total 78,859 bytes. These are source-size observations, not a stock-checker packaging verdict. Every candidate manifest is explicitly separate from final execution status in the receipts.

## Verification evidence

`compile_development.py` uses the exact Lean 4.33.1 release, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with `--trust=0 -j1 -M3500 -DElab.async=false -DwarningAsError=true`. It retains all stdout/stderr and command arguments and enforces 300-second command limits and a 3500 MiB sampled process-group memory cap.

The complete failed `development/run-001` is untouched. Its dependencies, `Cursors`, and segments 00–16 compiled cleanly. Segment 17 exited by external signal 9 after 130.46 seconds, with empty stdout/stderr and peak sampled process-group RSS 390,230,016 bytes. Neither the explicit time limit nor sampled memory cap was reached; the cause is unknown. This is a failed run, not an acceptance verdict.

`compile_split17.py` records the revised build under `development/run-002`. It validates and reuses only the unchanged successful source/object hashes from run 001, generates the untrusted midpoint, then strictly compiles the new midpoint/two half-segments/composition, the previously uncompiled segments 18–19, and final assembly. This development reuse does not replace the fresh canonical check.

The separate reviewer has independently checked the original literal chain and exact type contract and is reviewing the split. Canonical acceptance requires its fresh source snapshot, strict compilation, genuine per-module independent checker replay, and 45 named axiom reports. The revised runner covers 29 modules including the independent contract and makes 61 recorded commands. Its completed receipts determine acceptance.

No whole-H3, registered theorem, stock-checker, upstream PR, or merge claim is made by this handoff. No source in row607 or the original shared interfaces was changed.
