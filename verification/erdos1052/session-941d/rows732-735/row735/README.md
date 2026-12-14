# Exact original row 735: bounded full-cursor producer

Session `sess-20261214-0559-941d`; atomic claim `67914ce503049b0b75128d492ba68a66b16e4847`.

Status: **prepared; genuine cursor generation and Lean proof acceptance are pending**. The exact ordinary-table index is 548, base 17597, and search exponent 53. The complete original certificate comes from `61fa3e91347285df3e135ed9ecc204f34b9a0f56:lemmas/E1052H3Ced9/remaining/CellOrdinary17597.lean`: 1258 bytes, Git blob `d54f9de1cdd89811fff849ba6a38a090e56ba540`, SHA256 `417a6eb1d6d2948bb6990823f059ed623ef714f4752727f73fe572a2bdf4880d`.

## Preserved proof method

This is a reversible parameter-only adaptation of accepted Row715 producer `a55336d04e7c7078b5a2326e5f3629aa75d5493c`. Its actual source `276adb322867d77f5959939546627467cb9944a1` passed run49245632774 and was completed/released at `8b5e1c6338082fcf5541a166453db7ec8359bea0`. Only the original row/base/index/certificate/provenance substitutions differ; both producer files reverse byte-for-byte to the accepted template.

Preserve Witeg/d425/324f/ced9 authorship, f2f3 residual/cache interfaces and session7a76's complete-cursor segmentation method. The initial state remains `[(55, some ⟨2048, [31,223,607], Fraction.one⟩)]`. Every pending depth, optional state, lower bound, ordered tag, raw numerator/denominator and original instruction suffix remains intact.

Dynamic fuel16 generation continues until the full worklist empties and then demands exactly `([],0)`. It retains pending work after code becomes zero; a 512-segment bound fails closed. The original cutoff is `2^44 = 17592186044416`. The 960 encoded actions imply at least 60 segments; the actual count is not inferred from that lower bound. In this row the encoded count is exactly divisible by 16; full worklist termination remains mandatory even after those encoded chunks are exhausted.

The original monolithic proof failed with explicit kernel excessive memory after 80.338415 seconds at a 5000 MiB Lean heap limit. Its exact full failure record and canonical provenance are included. Do not repeat that unchanged whole-cell attempt.

## Generation and verification ABI

Stage the first three `input-bindings.json` entries at their exact destination paths in an isolated project. Compile them in order using the pinned genuine Lean4.33.1 runtime and retain their complete object families for untrusted generation. The original cell and failure JSON are references and must not be compiled.

With LEAN_PATH pointing to that project:

```text
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true -M3500 --run GenerateRow735.lean
python3 generate_modules.py --cursors ABS_PROJECT/row735-cursors.json --output EMPTY_GENERATED_DIR
```

The generator writes `row735-cursors.json` in its working directory. The emitter preserves arbitrary-size integers and original JSON text, writing the existing manifest/text exports, Cursors, contiguous SegmentNN modules and Final. All outputs remain unverified until the actual proof gate succeeds.

Final exposes `E1052Session941d.Row735.{position,accepted,closed}` and `E1052H3Ced9.Remaining.Ordinary17597.{position,accepted,closed}` with the complete unchanged original types. Append the independent `lemmas/E1052Session941d/Row735/Literal.lean` from `995f9c27f0c2bb7bd1536577bcbb495c2686706d`; the emitter does not create or modify that guard. Add its three `E1052Session941d.Row735Literal.*_literal` names and the three original aliases to the unchanged named audit inventory. Ordinary proof compilations remain silent.

For N actual segments, require N+6 source modules, 2N+15 verifier commands and N+26 named axiom targets. Preserve the unchanged 3500 MiB/300-second proof limits, strict synchronous trust0/warnings-as-errors compilation, a fresh proof project, explicit per-module kernel replay and standard-only axiom audit. Re-read all immutable candidate sources and dependencies before verification; generation objects are not proof evidence.

## Focused producer checks

One batched native Python3.12.16 execution passed 13 checks for this row: parser/compile checks, independent original/literal/alias type comparison, arbitrary-integer packing/cutoff reproduction, source/export byte/hash validation, silent output, and seven malformed-input rejections before output creation. Synthetic fixtures exercised only producer boundaries and were deleted; no synthetic module was compiled by Lean or published. The exact common test driver and captured PTY stdout are referenced by `review/native-producer-preflight.json`.

No genuine row 735 proof, registered H3/root result, stock-checker verdict, upstream acceptance or novel semantic-row count is asserted here.
