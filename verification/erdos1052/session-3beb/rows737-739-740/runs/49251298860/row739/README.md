# Row 739 authenticated native evidence

Session: `sess-20261214-0600-3beb`. This packet authenticates the original `Ordinary23893.position`, `Ordinary23893.accepted`, and `Ordinary23893.closed` contracts at ordinary row index 807. These are finite-row results; the complete H3 obligation and upstream Erdős 1052 theorem are not claimed proved by this packet.

## Fixed native execution

- Run `49251298860`, attempt 1, job `151521773133`, completed successfully on 2026-12-14 at 09:14:14 UTC.
- Workflow/controls commit: `8223439d0dde70f1d175973f78713ca4f01efeb3`.
- Exact source commit: `df37b2cf4d255edbd20ee3d17c3d5435f4847b7a`.
- Request SHA256: `880f59b77427eca9131d3ece24feb45c181756d1483cab773e6a0fb81f540e79`.
- Reviewed verifier SHA256: `ab3610371a6e1c52489a29736e4737e822d784f6e8a08b5548cc5002e7eeea1f`.
- Construction-audit SHA256: `9a60372a599313b863e88bba44a06f62c6a6b009e03be574c712c88bee30e562`.
- Exact Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

Actual coverage is 31 segments, 77 zero-exit commands, 38 strict compilations, 38 kernel replays and sealed objects, 40 bound inputs, and 37 project modules plus the independent explicit contract guard. Every command had no stop reason, no monitor error, and empty stderr. The maximum command took 59.425 seconds; maximum sampled process-tree RSS was 1,697,620 KiB. Every native command retained the 300-second and 3,500-MiB limits, and compiler commands used one thread and warnings as errors.

The native verifier replayed `PureNumericDefault` and its entire Init closure from an empty kernel environment, then checked every project module after its dependencies against frozen source/object identities, followed by the independent original-contract guard. The guard uses exact original literals and root-qualified theorem references with automatic implicit parameters disabled. Named axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`; `position` uses only `propext`.

## Complete text and ZIP authentication

The full fetched job log is preserved in `raw-job.log`. Its 337 base64 chunks reconstruct all 314 files under `text/`. Native stage events, command reservations, receipts, raw stdout/stderr, and all declared byte hashes agree. The untouched native `text/final-result.json` has SHA256 `99b97a82a004ec4e6434923cb787560e82e37c31920093b97609123130bb665f`.

Artifact `16733288724` was independently downloaded: 4,600,529 bytes, API SHA256 `a949aac425959405c4f24626bfff088e7a7440d80f1ff653b12a9d9cc3243fb4`. All 400 ZIP members passed CRC, size, SHA256, unique/safe path, and exact-member-set checks. Every exported text file matches its ZIP member byte-for-byte. All 38 native `.olean` objects and 40 bound input snapshots were separately read and matched the sealed manifests. No unbound native object or object sidecar was present.

`artifact-text/` preserves all bound source snapshots, the executing verifier, full SDK inventory, setup request/runtime logs, and copied foundation/guard build sources. Separate manifests record every native object, source, command, and ZIP-member binding. `authenticate_artifact.py` reproduces transport authentication from the downloaded ZIP and archived API/log inputs without executing Lean or artifact code. `execution-identity.json` binds the actual launch identifiers; no placeholder execution was used.

## Exact bytes and SDK scope

All file copying uses raw bytes decoded as UTF-8. `build_byte_exact_envelope.py` first requires every raw leaf to match `manifest.json`, then verifies that JSON serialization and decoding preserve every byte. This includes carriage returns in curl progress logs. The final remote readback must compare every remote leaf directly against this unchanged raw-byte manifest, not merely against the upload envelope.

The complete downloaded SDK inventory contains 7,496 entries and 1,204,621 bytes, SHA256 `9ddaccf79b17a34fc3f8a24dd251733685b2e575c75e3ee5f3008635ed3422f7`. The authenticated native producer checked official archive/binary identities and required the full runtime inventory to remain equal before and after proof checks. This supplemental audit independently downloaded and hashed the inventory document. SDK object bytes and the official SDK release payload are not ZIP members and were not downloaded again during this reconciliation.

The Git packet retains complete text evidence, all input source bytes, the inventory, exact verifier/audit code, and native-object hashes. The downloaded ZIP and native binary payloads remain in the local file and hosted artifact; they are not duplicated into this text archive. No Lean command was rerun during reconciliation.

The earlier row631 local aggregate replay terminated with signal 9 and remains an incomplete historical run with unknown cause. This successful row739 run does not relabel or erase it. Earlier archive newline-transport defects in rows697/712 were separately repaired; this packet uses the corrected raw-byte method from initial construction.

## Ownership handoff

The parent session may integrate this owned subtree and release row739's proved claim after the manifest-based remote readback passes. This isolated archive changes no proof source, independent guard, shared ledger, or shared branch state.
