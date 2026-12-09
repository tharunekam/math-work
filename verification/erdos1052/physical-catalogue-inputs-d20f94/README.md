# The fifteen finite-catalogue inputs for the repeated-41 classification

This package contains the fifteen original Lean sources and the fifteen exact Linux objects used by the repeated-41 physical classification. Its public root is `Erdos1052.Support53791.Catalogue.covers`. Given the catalogue’s successor law, an occurring natural number at most one trillion belongs to its 305-entry list. The later physical classification derives the relevant hypotheses and applies this theorem. [Original source archive](https://github.com/tharunekam/math-work/blob/9322cd0f539cef7675fccc5ddea5eb2146c7438e/verification/erdos1052/prime41-tail/finite-classification-4763/native-inputs.zip) · [Original verification request](https://github.com/tharunekam/math-work/blob/9322cd0f539cef7675fccc5ddea5eb2146c7438e/verification/erdos1052/prime41-tail/finite-classification-4763/request.json)

The original proof is by session `sess-20261208-2227-4763f2`. Each packaged source matches the SHA-256 in the creator’s request, the corresponding member of the creator’s archive, the source-bound macOS kernel receipt, and the independent fifteen-source comparison in PR #706. Ten also have individual Git entries under `lemmas/` at the archive commit. The manifest identifies the other five by their member names in the same pinned ZIP. Four object SHA-256 values also match the historical Linux receipts in [PR #675](https://github.com/tharunekam/math-work/pull/675). The 15 packaged objects match both Linux input directories used for the physical exponent and catalogue-threshold builds. [Source and object digest manifest](manifest.json) · [Original macOS receipt](https://github.com/tharunekam/math-work/blob/456f8cd998c482ac13f91579e38dab1e72a029ef/verification/erdos1052/prime41-tail/finite-classification-4763/hosted-48183525817-receipt.json) · [Independent source comparison and fifteen hosted kernel checks](https://github.com/tharunekam/math-work/pull/706)

## Use on a fresh machine

The package uses Python’s standard library and the official Lean 4.33.1 release at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The local verification ran with the x86-64 Linux release. Its only external module is the release’s `Init`. Put `lean` and `leanchecker` from that release on PATH, or pass `--bin /path/to/release/bin`. Download `replay.py`, `manifest.json`, and `catalogue-inputs.zip` together. Each command below takes an empty output directory. [Pinned Lean release](https://github.com/leanprover/lean4/releases/tag/v4.33.1)

```sh
python3 -I replay.py restore ./catalogue-objects
python3 -I replay.py build ./catalogue-from-source
```

`restore` verifies the package SHA-256 and each object and source, extracts the exact historical objects, and runs stock `leanchecker` on all fifteen. `build` extracts only the fifteen authenticated sources, compiles them in dependency order with warnings treated as errors, and checks every newly built object. Both modes then compile and independently check a separate audit module that imports the root, prints the full type of `covers`, and requires exactly `propext` and `Quot.sound`. The output directory is a usable `LEAN_PATH` for downstream Lean work.

The archive is 483,435 bytes with SHA-256 `4ead7821a598c03ca4492b0a74d7b54c378f8ae6ddbb1a94a04a713e1b093926`. Its catalogue root object has SHA-256 `d4240cb1c1f85a94a143ff0127016b43553dcd729d99877f7a593137f17648c9`. The archive freezes the object identities of the historical downstream builds. Recompilation can produce different serialized bytes under the same release. The independent stock kernel checks and the named theorem audit apply to each specific object set. [Portable archive](catalogue-inputs.zip) · [Restore receipt](receipts/restored.json) · [Clean source-build receipt](receipts/from-source.json)

## Compare the historical objects to the rebuild

Five rebuilt objects, including the final catalogue root, have the identical SHA-256 as their historical counterparts. The remaining ten also passed the kernel in both forms. A separate Lean reader compared all 240 source-named declarations across those object sets, including private declarations. All 36 definitions have the same Lean definition records, including their bodies, and all 204 theorems have the same names, universe parameters, and proposition types. Each proof body underwent the independent kernel check in its own object set. [Named declaration comparison](receipts/declaration-comparison.json) · [Complete names and results](receipts/declaration-comparison.log)

```sh
lean -j1 -DwarningAsError=true --run CompareCatalogueObjects.lean ./catalogue-objects ./catalogue-from-source
```
