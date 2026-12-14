# Exact original row716 one-stage full gate

Session: `sess-20261214-0600-9a73`.
Scope: `h3_row716_ordinary20149_compact_9a73`.
Atomic claim: `fccf06660470d3197e30459dc3e368debaf160ca`.
Frozen proof source checkpoint: `89bf337b2994a3f4d2924e71899cdc4df72e93b4`.

## Prepared state

The launch in this packet is disabled. No hosted workflow was activated and no local source proof or native kernel replay was performed during this preparation. The proof source packet SHA256 is `12d004a59243d65a3d1f65ac4bc858075e1ba8ce8494a9f0163dd91b9f35311a`. Only a later successful, authenticated strict source/native gate establishes this row.

The target is the unchanged original ordinary row: packet716, base20149, table index654, search exponent53, cutoff2^48. Original source commit is `61fa3e91347285df3e135ed9ecc204f34b9a0f56`, path `lemmas/E1052H3Ced9/remaining/CellOrdinary20149.lean`, Git blob `38cd79eabcbaca5065796b1259e1cdc1f8d36d65`, SHA256 `e899562b6c7ad7fa0346a9012799404e2b9308a8fd00a7366c6427080de119bf`.

The bounded untrusted generator consumed830 original actions:828 encoded actions and two implicit zero actions. Twenty-six segments cover offsets0,32,...,800,830; final fuel30. Four batches contain indices0–7,8–15,16–23 and24–25, preserving each standalone declaration body exactly. The selected source closure contains12 modules and404033 bytes, with66 unique named axiom targets. The three original literal position/test/closure contracts have no additional hypotheses. Generator comparisons and static reviews are candidate evidence, not Lean proof acceptance.

## Gate and source admission

The verifier is adapted from the accepted row692 full gate (run49241497057). Its resource recording, immutable source bindings, strict compiler/native invocation, recursive axiom parsing and final input/object/runtime stability logic remain unchanged. Only row identity, exact header/certificate, action/segment counts, contract names and owned paths differ. `adaptation-check.json` records the AST comparison and every receipt label identifies `original_row_716_proved`.

The manifest binds every original header, source-packet input, standalone segment body, selected batch, foundational module, Final module and audit. Admission requires complete disjoint coverage, exact declaration-body batching, topological imports, no unsafe/custom-axiom shortcuts, and the exact original literal signatures. The shared numeric source is the unchanged committed row692 input; sparse checkout explicitly includes `verification/erdos1052/session-9a73/row692/inputs`.

The native project starts from source only. Each of12 selected custom modules must compile under the pinned official Lean4.33.1 toolchain with `--trust=0 -j1 -M3500 -DElab.async=false -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false --json`, followed by a separate `leanchecker -v` replay. This is per-custom-module native replay, not `--fresh` replay of all Init dependencies. Expected recorded commands:26, including installer and version.

The fixed policy is one thread,3500MiB Lean heap and measured RSS acceptance,300seconds per command,2700seconds for the stage, and bounded command output. The recorder retains sampled process-group RSS, wait4 peak RSS, raw streams and sticky limit violations. It does not claim an address-space cap. These proof bounds are distinct from the local untrusted diagnostic's2200MiB/300second policy.

All66 intended names must appear exactly with only `propext`, `Classical.choice` and `Quot.sound`; the literal audit also repeats14 final/contract reports. No prior pilot result is used. A successful receipt has `status=ROW716_ACCEPTED`, `success=true` and `original_row_716_proved=true`. Whole-H3 and stock-verdict fields remain false/null.

## Files and verification

`verify.py`, `export.py`, `install-lean.sh`, `prepared-workflow.yml`, `manifest.json` and `launch.json` form the pinned gate. `build-manifest.py` reproduces the manifest from exact owned proof and source roots. `static-preflight.json`, `syntax-preflight.json` and `adaptation-check.json` record executed source/syntax/AST admission checks only. The installed workflow is byte-identical to `prepared-workflow.yml`.

The workflow exports lossless uncompressed base64 chunks under `ROW7169A73_EXPORT` and retains a complete90-day artifact containing source snapshots, native objects, command streams, resource samples and hash inventories. Review must authenticate actual run/head identity, artifact ZIP digest, all exported bytes, every source/native command, the original literal signatures and all named axiom reports before recording PROVED. Failures remain failures with their original evidence.

This packet does not change any peer scope, activate a workflow, prove the wholeH3 theorem, obtain a stock checker result, or submit upstream.


## Activation

Root enabled the active launch after independent static review. The original disabled launch is archived as `launch-disabled-reviewed.json`. Any prepared packet map describes that disabled candidate. Formal acceptance remains pending the authenticated complete source/native receipt.
