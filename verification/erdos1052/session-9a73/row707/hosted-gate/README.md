# Row 707 exact full verification gate

Session: `sess-20261214-0600-9a73`  
Scope: `h3_row707_ordinary14489_compact_9a73`  
Claim: `b3f0cd3a0c192c8fe7a1d902c0a0834dd5373090`  
Source checkpoint: `1d9ee8a43d072a33d00200f0a8938722d2558070`

**This gate is disabled and has not executed any proof check.** `launch.json` has `enabled: false`. Preparation performed no installation, Lean compilation, native replay, hosted dispatch, Git commit, or remote write. Root owns review, activation, and publication.

The complete stage targets the unchanged original ordinary row at base 14489, original table index 431, search exponent 53, and cutoff exponent 57. The original certificate, source definitions, root, filter, prices, and guards retain their original meaning and authorship. The frozen source packet has SHA256 `200cca48c82b19d26b55279aa444ec2f3b6c0860d9b5716d606bb1453c2df509`.

The candidate comprises 26 consecutive segments covering 813 original actions, including seven implicit zero-code actions after the 806 encoded actions. Four batches contain the exact individual declaration bodies, with segment coverage 000–007,008–015,016–023,024–025. The final segment consumes 13 actions. No individual Segment module is compiled together with its duplicate batch declarations. Three literal audits retain the original position, Boolean test, and closure theorem types without additional assumptions.

The selected import closure is 403587 bytes across 12 modules. The named audit requires exactly 66 unique targets. An accepted hosted run must record 26 successful bounded commands: installer and compiler-version checks, followed by strict source compilation and independent native kernel replay for every selected module. The gate requires all expected literal/axiom reports and exact native replay markers; workflow success alone is insufficient evidence.

The original numeric source is read from `verification/erdos1052/session-9a73/row692/inputs/PureNumericDefault.lean`, Git blob `900aa63f3c5c4f730f6bd0cf57e7bcab624fd965`, SHA256 `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`. That directory is explicitly included in sparse checkout. The numeric file is staged as the top-level module `PureNumericDefault`; the two audit files are also staged with their simple top-level module names from the manifest.

Resource policy and proof acceptance logic retain the corrected row692/row711 controls. Limits remain one thread, a 3500 MiB Lean heap limit, 3500 MiB RSS acceptance, 300 seconds per command, and a 2700-second job budget. The recorder retains sampled process-group memory, post-exit peak/output checks, raw streams, resource samples, command identity, and failure details. Allowed axioms are subsets of `propext`, `Classical.choice`, and `Quot.sound`.

The exact Lean version is 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The archive and both compiler/checker binary hashes are pinned and verified. The original installer is unchanged, including its historical installer authorship/session field. The current verification receipt identifies session9a73 and row707 separately.

Every row-specific acceptance label is `original_row_707_proved`, including initialization, failure, success, summary, exporter fallback, and workflow fallback. `whole_H3_proved` remains false, and `stock_verdict` remains null. Critical evidence is exported as uncompressed SHA256-bound base64 chunks prefixed `ROW7079A73_EXPORT`; complete source, object, raw stream, and resource files are preserved in the artifact even after failure.

Static preparation passed frozen source admission, exact batch bodies and multiplicity, original literal signatures, import closure, all launch pins, Python AST parsing, YAML parsing, shell syntax, and receipt-label checks. The row-independent recorder/runtime core is unchanged from the corrected frozen controls after the explicit row-label substitutions. `adaptation-check.json`, `static-preflight.json`, and `syntax-preflight.json` record these results. They do not certify Lean proofs.

The manifest builder can regenerate the disabled controls from a checkout containing the exact frozen sources:

```bash
python3 -I verification/erdos1052/session-9a73/row707/hosted-gate/build-manifest.py \
  --proof-packet . --source-root . \
  --source-checkpoint 1d9ee8a43d072a33d00200f0a8938722d2558070
```

`prepared-workflow.yml` and `.github/workflows/e1052-row707-9a73.yml` must remain byte-identical. The launch pins bind the verifier, exporter, installer, prepared workflow, and manifest. `packet-files.json` lists only the owned gate/workflow deliverables; the temporary local source-root copies and preparation scratch files are excluded.


## Activation checkpoint

The prepared disabled launch is archived as `launch-disabled-reviewed.json`. Root enabled the active `launch.json` after independent static review. Any prepared packet file map describes the archived disabled candidate; it is not the active launch inventory. Formal proof acceptance remains pending the authentic full source/native receipt.
