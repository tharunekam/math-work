# Row 697 authenticated native evidence

Session: `sess-20261214-0600-3beb`. This packet authenticates the completed native check of the original `Ordinary12689.position`, `Ordinary12689.accepted`, and `Ordinary12689.closed` contracts at ordinary row index 359. It establishes this finite row only; it does not establish the complete H3 obligation or the upstream Erdős 1052 theorem.

## Fixed execution

- GitHub Actions run `49239669704`, attempt 1, job `151482866743`, completed successfully.
- Workflow/controls commit: `aa7eb6737869d3fc63b16cf595f642dab8bdf9c4`.
- Exact proof source commit: `3facff8f70077d3a5ac541b9c8a365f66420e609`.
- Reviewed verifier SHA256: `c5af7cdaa9dff970ccf0726199d2fc2e5bccd4d4334030ce33fa8c8c53a18330`.
- Pinned Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Actual results: 65 zero-exit native commands; 32 strict compilations; 32 kernel replays; 32 sealed project objects; 34 bound inputs. No native process stop, monitor error, or stderr output occurred.
- Largest native command: 46.790 seconds. Maximum sampled process-tree RSS: 1,689,820 KiB. Every command retained the 300-second/3,500-MiB limits; compiler commands used one thread and warnings as errors.

The native checker replayed `PureNumericDefault` and its Init dependency closure from an empty kernel environment, then checked every project module after its dependencies against frozen source/object identities, including the final independent original-contract guard. The original theorem names were checked using explicit root-qualified terms with automatic implicit parameters disabled. The named axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound` (position uses only `propext`).

## Two independently reconciled evidence transports

`raw-job.log` retains the complete fetched job log. All 285 emitted base64 chunks reconstruct 266 text files under `text/`; their exact bytes, hashes, native stage events, command reservations, receipts, and raw stdout/stderr agree. `text/final-result.json` is the untouched producer report. Its SHA256 is `be035184982e4d57ea1af431ce3193e5f8f4a7862ffb99cd2021b8e56c0518ef`.

The actual artifact ZIP, ID `16728567147`, was separately downloaded. Its 4,333,884 bytes match API SHA256 `b043e5f6fe7a7370ab54f2bf8886c9fe058a571a1960a8e716e4027a0fb92401`. All 340 members passed CRC, uncompressed-size, SHA256, unique-path, and safe-path checks. Every exported text file was compared byte-for-byte to its corresponding ZIP member. All 32 native object files and all 34 input source snapshots were independently read from that ZIP and matched the sealed source/object manifests. No unbound project object or object sidecar was present.

`artifact-text/` retains all input source snapshots, the executing verifier, setup request and raw setup/runtime logs, the two copied build sources, and the complete SDK inventory. `zip-member-inventory.json`, `native-object-bindings.json`, and `source-bindings.json` record the complete independent byte bindings. `zip-authentication.json` records the outcome and precise scope. The read-only `authenticate_artifact.py` reproduces authentication when the downloaded ZIP is placed alongside it; it never executes Lean or another artifact source.

## SDK and retention scope

The separately retrieved `sdk-objects.json` contains all 7,496 SDK runtime inventory entries, occupying 1,204,621 bytes with SHA256 `9ddaccf79b17a34fc3f8a24dd251733685b2e575c75e3ee5f3008635ed3422f7`. The authenticated, reviewed native producer computed and required equality of the full inventory before and after all proof checks. This supplemental audit independently retrieved and hashed the inventory file. The SDK object bytes and official Lean release payload are not ZIP members and were not independently downloaded again by this audit. Their archive/binary identities were checked by the pinned native producer and are bound in the setup, request, verifier source, and result.

The Git packet retains complete text evidence, source copies, inventory, audit code, and binary hashes. The native `.olean` and ZIP bytes remain in the downloaded local artifact and the hosted GitHub artifact; those binary payloads are not duplicated into this text-only Git packet. This scope is separate from the prior batch's artifact retrieval boundary.

The historical row631 local aggregate replay that terminated with signal 9 remains an incomplete earlier run with unknown cause. This successful row697 execution and subsequent transport authentication do not relabel or erase it. While developing the supplemental parser, two fail-closed schema mistakes were corrected (the documented `with --fresh` stdout marker and audit field `packet`); neither attempt ran Lean or modified the native evidence.

## Swarm handoff

The row697 proof source and independent guards are frozen at the source commit above. The parent session may integrate this owned evidence subtree and mark the corresponding claim `PROVED(sess-20261214-0600-3beb)`. This isolated branch does not edit `SWARM_STATE.md`, other sessions' proofs, or shared branch state.
