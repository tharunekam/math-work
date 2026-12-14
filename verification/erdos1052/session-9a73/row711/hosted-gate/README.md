# Row 711 exact full verification gate

Session: `sess-20261214-0600-9a73`  
Scope: `h3_row711_ordinary8573_compact_9a73`  
Claim: `b3f0cd3a0c192c8fe7a1d902c0a0834dd5373090`  
Source checkpoint: `27d557a80127f19d46ccf9063d22a786e93cb4bf`

This is one complete source/native verification stage for the unchanged original ordinary row at base 8573, original index 198. The candidate uses 26 consecutive segments covering 805 original actions, including two trailing zero actions after the 803 explicitly encoded actions. Four batches cover all 26 segments, and the named audit covers 66 declarations.

The checked source closure is 403,795 bytes across 12 modules. The shared numeric source is read from `verification/erdos1052/session-9a73/row692/inputs/PureNumericDefault.lean`, with the original blob and SHA256 pinned in the manifest. The workflow includes that directory in sparse checkout.

`launch.json` is disabled. Creating this packet performed no installation, Lean compilation, native replay, hosted dispatch, or Git write. Static preparation passed source hashes, exact segment bodies and coverage, literal original signatures, Python/YAML/bash syntax, launch pins, and explicit receipt-label checks. Formal acceptance remains pending execution of the complete hosted gate.

The verifier retains the corrected row692 gate's resource/runtime/source/native core. Hosted limits remain one thread, 3,500 MiB, 300 seconds per recorded command, and a 2,700-second whole-job budget. An accepted run requires 26 recorded commands, including version checks, strict source compilation, separate native kernel replay of every selected module, complete literal contracts, and the exact named axiom report set. Permitted axioms remain `propext`, `Classical.choice`, and `Quot.sound`.

Every result field for this row is named `original_row_711_proved`. Initialization, failure, accepted-run, summary, fallback-export, and workflow receipts use the same label. `whole_H3_proved` remains false, and no stock verdict or publication is asserted.

The manifest builder is a static helper. From a checkout containing the pinned sources, it can regenerate the inert control manifest with:

```bash
python3 -I verification/erdos1052/session-9a73/row711/hosted-gate/build-manifest.py \
  --proof-packet . --source-root . \
  --source-checkpoint 27d557a80127f19d46ccf9063d22a786e93cb4bf
```

The prepared workflow and `.github/workflows/e1052-row711-9a73.yml` must remain byte-identical. The launch pins bind the manifest, verifier, exporter, installer, and prepared workflow. Root owns activation and remote commits.


## Activation checkpoint

The prepared disabled launch is archived as `launch-disabled-reviewed.json`. Root enabled the active `launch.json` after independent static review. Any prepared packet file map describes the archived disabled candidate; it is not the active launch inventory. Formal proof acceptance remains pending the authentic full source/native receipt.
