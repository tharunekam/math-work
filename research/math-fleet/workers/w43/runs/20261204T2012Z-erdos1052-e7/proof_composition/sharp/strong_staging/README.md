# Strong checker computational staging

This bounded computational milestone passes Lean 4.33.1 with one thread,
a 2 GiB Lean memory cap, warnings treated as errors, and kernel reduction.
The five modules took 18.170187 seconds total; the largest process used
1,141,388 KiB RSS. All eight reported declarations use only `propext` and
`Quot.sound`. There is no native evaluation, custom axiom, or accepted placeholder.

This staging does not establish the mathematical soundness of the Strong
checker. Its mathematical roots were left untouched. The source snapshots
record exactly which draft computations were copied while their mathematical
proofs were being checked independently. The full exponent-seven target is open.

## Exact computational extraction

`SevenHighStrongData.lean` copies `threeCapacity`, `classNumerator`,
`classDenominator`, `sharpOk`, and `sharpCheck`, preserving their bodies and
namespace. `SevenFixedStrongData.lean` copies the latter four declarations.
They import only the corresponding already verified base data module.
Neither Mersenne-tail nor seed-budget mathematical imports are needed to
execute these natural-number formulas.

The High computation removes one three-bottom slot when the large binary
seed is absent, with no additional reserved multiplicative factor. Both
High and Fixed use the mod-three potential and the rational Mersenne bound,
expressed as exact integer inequalities. This is an observed, source-bound
computational configuration, not an assertion that its soundness proof has
already passed.

The staged files use the eventual mathematical namespaces. Do not import
them together with an unsplit Strong mathematical module that redeclares
the same definitions. The temporary objects live in a separate build
directory; an authorized later extraction can make each mathematical module
import its data module exactly once.

## Verified fixtures

The High pilot reuses the same three packed chunks from the earlier
fifteen-node source-derived fixture. It proves that the current Strong
checker accepts both closed child chunks and the parent with their two
explicit cut holes. The original payload remains 376 bits before three
sentinels. Its existing original-checker proofs remain valid.

The Fixed pilot is a separate genuine fifteen-node, height-three subtree
from the previously retained fixed-five prefix. It has six root branches,
`N = 1048574`, `U = 5953952`, and `V = 23815808`. Its immutable fixture is
`generator/sharp-packing-pilot-fixed-five.json`, SHA-256
`c4586269fd953c7ba6b66947baac3ce88414a837129c935a9702afc609208233`.
That fixture records the source chunk and checkpoint identities. No new
broad search was run to create it.

`SharpFixedPacking.lean` specializes the same transparent decoder to an
explicit fixed prime. The Python generator first reconstructs and validates
the implicit candidate lists with the frozen version-one search model,
then checks an independent exact roundtrip. The single packed Fixed
certificate contains 370 payload bits before its sentinel. Lean proves
sentinel consumption and acceptance by both the original and Strong Fixed
checkers at anchor five, each with an empty hole list.

## Reproduction and receipts

The staged sources and their immutable snapshots are sufficient for replay:

```bash
source /workspace/scratch/0cb2449a39b6/lean-env/environment.sh
python check_strong_data.py
python check_fixed_data.py
```

Run these from the parent `sharp` directory, with the earlier data objects
available in `audit/seven-data-split-build`. Source hashes, exact commands,
Lean version, exit statuses, output, resource caps, and axiom reports are in
`data.receipt.json` and `fixed.data.receipt.json`. Both drivers reject changed
inputs or dependencies. The first-stage extraction and packing scripts are
included for provenance; their source snapshots are never silently replaced.

Decoder provenance follows @nocluetoday's FiveHigh varint design in
open-math-agents PR #52334, immutable head
`437342f54bc5f1b4e2771b7175215298c7bbe742`. The implicit-child format and
transparent insertion sorting are worker adaptations; every accepted result still
requires a separate kernel check of the Boolean certificate result.

The complete failed initial aggregate and its receipt are preserved in the
parent directory as a deterministic gzip/base64 archive, with a separate
archive manifest. Those diagnostic files are excluded from accepted proofs.
