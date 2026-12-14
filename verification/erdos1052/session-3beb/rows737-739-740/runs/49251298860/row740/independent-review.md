# Independent result and archive review: original packet row 740

**PASS for the exact original finite row.** GitHub Actions run [49251298860, attempt 1](https://github.com/tharunekam/math-work/actions/runs/49251298860), job [151521772751](https://github.com/tharunekam/math-work/actions/runs/49251298860/job/151521772751), completed successfully. This review authenticates that existing native run and its downloaded artifact; it does not rerun Lean or assert that the complete Erdős 1052 problem or the whole H3 assembly is proved.

## Immutable inputs and exact theorem contract

- Session: `sess-20261214-0600-3beb`; independent reviewer: `/root/audit_prs`.
- Controls: `8223439d0dde70f1d175973f78713ca4f01efeb3`.
- Proof source: `df37b2cf4d255edbd20ee3d17c3d5435f4847b7a`.
- READY request SHA-256: `880f59b77427eca9131d3ece24feb45c181756d1483cab773e6a0fb81f540e79`.
- Verifier SHA-256: `ab3610371a6e1c52489a29736e4737e822d784f6e8a08b5548cc5002e7eeea1f`.
- Construction audit SHA-256: `9a60372a599313b863e88bba44a06f62c6a6b009e03be574c712c88bee30e562`.
- Final result SHA-256: `a71dbe8d0005a0115e0feb7404b406ae644ba1ff2f30e1d89289b6455c699e22`.

The original cell is ordinary base **6637**, table index **130**, with the original search exponent **53**. Its source is `lemmas/E1052H3Ced9/remaining/CellOrdinary6637.lean` at original commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56`, Git blob `76c74862a0e7dcb05c416ff29f678c22f3440406`, SHA-256 `fd5fd13e281034e4a405b2912bb705d094286ca06a904021feb20dc915c56b7b`. The independent explicit guards bind the canonical `position`, `accepted`, and `closed` propositions to the unchanged original constants and certificate. The canonical axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

The final frozen static-review JSON, Markdown, and script are included under `source-review/`. They authenticate all three sibling source constructions and the final local request pin. The current result verdict and archive cover row 740 only. Activation readback and sibling receipt integration remain the parent agent's separate work.

## Native proof evidence

All **77 commands** have matching events, immutable reservations, receipts, command arrays, working directories, stdout and stderr bindings. All commands exited zero, every `stopped_by` and `monitor_error` is null, and all stderr streams are empty. The run contains **38 strict compilations and 38 kernel replays**, including the fresh `PureNumericDefault` root, the complete closed project import graph, and the explicit contract guard. There are **37 project modules plus the guard**, **40 bound inputs**, and **31 certificate segments**. Generated objects are sealed and tied to the same sources and SDK inventory. The maximum observed command duration is **42.935 seconds** and the maximum process-tree RSS is **1,690,468 KiB**, within the unchanged 300-second/3500-MiB per-command limits. Total command time is **172.253 seconds**.

Independent decoding reconstructed **314 text files from 337 ordered `E1052_TEXT` chunks**. Both JavaScript and Python checks authenticated chunk order, declared lengths, canonical base64, UTF-8 round trips, file order, and complete SHA-256 values. The archived `job.log` is the exact UTF-8 byte representation of the GitHub connector's decoded log content: 616,928 bytes, SHA-256 `35c30745b81681ece46fc88645ec11b6718eec5d5369e46dba403df94e8e9bfc`. This is not a claim about an unobserved HTTP compression or wire encoding.

## Downloaded artifact and archival coverage

Artifact **16734272269**, `e1052-row-740-3beb-49251298860-1`, was downloaded once from the recorded GitHub API origin. The exact **4,511,198-byte ZIP** matches both the API digest and the downloaded bytes: SHA-256 `f0bc8598514c59bdaee8cab0cdeaf926f7797359bbde9442b9f6ec2a4da3eb12`. Every one of its **400 unique safe members**, totaling 15,522,987 uncompressed bytes, passed CRC, size and SHA-256 authentication. All **38 generated object files** match the native proof receipts. The full **7,496-entry SDK inventory** is preserved and authenticated at SHA-256 `9ddaccf79b17a34fc3f8a24dd251733685b2e575c75e3ee5f3008635ed3422f7`.

Every **362 non-object ZIP member** is preserved exactly once: 314 under `text-evidence/` and 48 additional files under `artifact-evidence/`. The archive includes the complete original input source copies, the exact executing verifier, setup receipts, full SDK inventory, decoded job log, independent reviewer, and manifest files. `archived-zip-text-files.json` maps each preserved member to its original ZIP path and raw-byte hash. The downloaded ZIP and the 38 binary object payloads remain authenticated external artifacts; their complete member hashes and sizes are in `artifact-members.json`. Individual SDK object payloads are not part of this artifact and were not independently redownloaded.

All archived content is bound using raw `read_bytes()` values. In particular `artifact-evidence/setup/runtime.log` retains **911 bytes, six carriage returns and eight line feeds**, SHA-256 `2db4cae65eff0187c57fa63deab8f5ab71c9fa742e885318ccf616521cb31160`, Git blob `654d1abc3fa7b564d97e4f050fca9cc1c6a565c0`. A prepublication reviewer-only CR/LF counter correction is disclosed in `reviewer-notes.json`; it did not change any raw payload, source, proof receipt, hash or verdict. No native proof was rerun.

`archive-manifest.json` binds every other published leaf to its raw byte count, SHA-256, Git blob, mode, and CR/LF counts. It intentionally excludes itself to avoid a circular self-hash. The publication review separately authenticates the manifest and all remote tree leaves against these original raw-byte bindings, including the ZIP-backed member map.
