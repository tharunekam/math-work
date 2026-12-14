# Row 712 authenticated native evidence

Session: `sess-20261214-0600-3beb`. This packet authenticates the original `Ordinary4001.position`, `Ordinary4001.accepted`, and `Ordinary4001.closed` contracts at ordinary row index 39. These conclusions concern this finite row. The full H3 obligation and upstream Erdős 1052 theorem are not claimed proved here.

## Actual native execution

- Run `49245357905`, attempt 1, job `151501786928`, completed successfully on 2026-12-14 at 08:37:22 UTC.
- Workflow/controls commit: `8f955ad59ec2d39bf59a64ece3f7ae5b119fb4ad`.
- Exact proof source commit: `2312f9a7bcd3328bc75be8c90b0eb0c343f15e9f`.
- Pinned request SHA256: `b7c3fab422c3e51d17da0e66e01517345c7959537943213cd235bdeb36d57333`.
- Reviewed verifier SHA256: `f996f6d3e0caf18bbcc06fc3c700d6814a6ed3e4c12a7df98967b62727ef9179`.
- Exact Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Actual coverage: 27 segments, 69 zero-exit native commands, 34 strict compilations, 34 kernel replays and sealed project objects, 36 bound inputs, and 33 project modules plus the independent contract guard.
- Every native command had no stop reason, no monitor error, and empty stderr. The maximum command took 46.893 seconds; maximum sampled process-tree RSS was 1,706,856 KiB. Limits remained 300 seconds and 3,500 MiB for every process; compiler commands used one thread and warnings as errors.

The checker replayed `PureNumericDefault` and its entire Init dependency closure from an empty kernel environment, then checked every project module after its dependencies against frozen source/object identities, followed by the independent explicit contract guard. That guard uses the exact original proposition literals and root-qualified theorem references, with implicit parameters disabled. The named axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`; `position` uses only `propext`.

## Complete text and artifact reconciliation

The full fetched job log is retained as `raw-job.log`. All 301 emitted base64 chunks reconstruct 282 text files under `text/`. Each command reservation, receipt, stage event, raw stdout/stderr, and its declared digest agrees. The untouched producer result, `text/final-result.json`, has SHA256 `a70ef712dce9dc213a1cd3ff770a2ae02f0eed1d6949ee848a10dfa4d6812b70`.

Artifact `16730974156` was independently downloaded. Its 4,595,703 ZIP bytes match API SHA256 `bf465ac328bf8523a546a39a7807256fec1e8fd57184ecf39b6da8de7c669d5c`. Every one of its 360 members passed CRC, byte-size, SHA256, unique-path, and safe-path checks. The exact member set equals the expected exported evidence, bound source copies, sealed native objects, setup files, verifier, inventory, two copied build sources, and process lock. No extra object or object sidecar was present.

All 282 exported text files were compared byte-for-byte with the corresponding ZIP members. All 34 native `.olean` objects and all 36 input snapshots were independently read from the ZIP and matched their sealed hashes. `artifact-text/` retains every source snapshot, the exact executing verifier, setup request/runtime logs, copied build sources, and complete SDK inventory. The member, source, object, and command binding manifests preserve all independently checked identities.

`authenticate_artifact.py` performs only read-only transport authentication; it never executes Lean or artifact code. Placing the original downloaded ZIP beside the archived script and its raw API/log inputs permits reproduction. `supplemental-audit-execution.json` records the successful invocation. The adaptation diff records the row712 pin/count updates from the previous accepted transport-authentication script and the added exact-member/request-byte checks.

## SDK and retention scope

The downloaded full SDK inventory contains 7,496 entries and 1,204,621 bytes, SHA256 `9ddaccf79b17a34fc3f8a24dd251733685b2e575c75e3ee5f3008635ed3422f7`. The authenticated native producer checked the official release archive and executable identities and required the entire runtime inventory to match before and after all proof checks. This supplemental audit independently retrieved and hashed that inventory document. SDK object bytes and the official release payload are not ZIP members and were not independently downloaded again during reconciliation.

This Git packet preserves complete text evidence, bound source bytes, the full SDK inventory, executable verifier source, audit source, and all native-object hashes. The downloaded ZIP and native `.olean` payloads remain in the local downloaded file and hosted artifact; those binary bytes are not duplicated into this text archive. No additional Lean run was used to obtain this result.

The historical row631 local aggregate replay that terminated with signal 9 remains an incomplete earlier run of unknown cause. This successful row712 run and its independent transport authentication do not relabel or erase it.

## Ownership handoff

The parent session may integrate this owned subtree and release row712's proved claim. This isolated archival branch changes no proof source, independent guard, shared ledger, or shared branch state.
