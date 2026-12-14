# Row 690: actual proof gate and artifact authenticated

Reviewer: `/root/audit_prs`, session `sess-20261214-0600-3beb`.

**PASS for the exact original row 690 contracts.** [Run 49239669704, attempt 1](https://github.com/tharunekam/math-work/actions/runs/49239669704), [job 151482867162](https://github.com/tharunekam/math-work/actions/runs/49239669704/job/151482867162), completed successfully under controls commit `aa7eb6737869d3fc63b16cf595f642dab8bdf9c4`. This review authenticated the existing native execution and its original artifact; it did not rerun Lean.

## Exact target and commands

The frozen proof-source commit is `3facff8f70077d3a5ac541b9c8a365f66420e609`. Original row 690 is ordinary base 7417, original table index 161, exponent 53, with the full original certificate unchanged. Its position, acceptance, and unconditional semantic closure contracts were checked through literal `_root_`-qualified `@` applications with automatic implicit parameters disabled. The three named theorem reports contain only the allowed standard axioms. Position uses `propext`; accepted and closed use `propext`, `Classical.choice`, and `Quot.sound`.

The verifier is 31,988 bytes, SHA-256 `c5af7cdaa9dff970ccf0726199d2fc2e5bccd4d4334030ce33fa8c8c53a18330`; the construction audit SHA-256 is `7b0cd112041d83f7406dc10a59d866a2b66af54cc03c4c9e8e93688e88b2b23e`.

All 63 actual stage events were reconciled against the final report, individual receipts, prelaunch reservations, working directories, exact argument arrays, standard output, and standard error. They comprise one version query, 31 strict compilations, and 31 kernel replays. The fresh PureNumericDefault replay covers the whole pinned Init closure, followed by every module in the 30-module project import closure and the separate explicit-contract module. There is exactly one fresh root, no missing module, no unbound object sidecar, and no proof-stage retry.

Every command exited zero with no watchdog or monitor error. Every standard-error stream is empty, and ordinary compilation output is empty. The longest command took 59.506 seconds; maximum sampled process-tree RSS was 1,695,704 KiB. Total command duration was 172.615 seconds. The declared limits remained 300 seconds and 3500 MiB per command, with one thread.

The Lean SDK archive, both runtime binaries, version 4.33.1 and Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` match the finalized request and actual records. All 33 bound input sources match the independently inspected source bytes and the frozen Git tree.

## Text and original ZIP

The decoded GitHub job log is 514,046 UTF-8 bytes, SHA-256 `1ba475eea5eaf696befd2d750ac9712d6379754493578756535997a55f8e6566`. Independent JavaScript and Python reconstruction agreed on all 277 ordered chunks and 258 complete text files, totaling 219,608 bytes. Every chunk index, size, Base64 encoding, UTF-8 round trip, and full-file SHA-256 was checked. Final-result SHA-256 is `8fad1f5309e162bb29f54efa14253637cc7ab51b9bd88fcaeb9d6e7b6580f4a2`.

Original artifact ID **16729705201** contains **4,529,209 bytes**. The downloaded ZIP SHA-256 is **`34f211639387b95a01a21cb57e3cc059b7240c4119954acfce0b6db9d4d6f018`**, equal to the GitHub API digest. All **330 ZIP members**, totaling **15,666,582 uncompressed bytes**, were read and checked for unique safe names, exact size, CRC32 and SHA-256. The ZIP copies of all reconstructed text files are byte-identical. All **31 generated object files** match their sealed object bindings.

The complete **7,496-entry SDK inventory** was retrieved from the ZIP and authenticated, including the pinned compiler and checker binary entries. Its 1,204,621 bytes have SHA-256 `9ddaccf79b17a34fc3f8a24dd251733685b2e575c75e3ee5f3008635ed3422f7`. The inventory records the native runner's complete SDK snapshot; individual SDK object bytes are not members of this artifact and were not separately redownloaded.

## Preserved evidence and limits

`text-evidence/` retains every reconstructed file exactly. `artifact-evidence/` retains the full SDK inventory, exact executing verifier, finalized request, and all 33 bound source snapshots. `artifact-members.json` records every ZIP member's size, CRC and SHA-256. The metadata, original decoded log, independent source bindings, download receipt and reproducible reconstruction code are preserved alongside this review. The original ZIP remains available through the GitHub artifact endpoint and was also downloaded locally; this Git subtree preserves its authenticated contents and member bindings rather than duplicating all generated binaries.

The source-construction review is included separately. It is a static review and must not be confused with the actual native proof verdict above. Neither this row completion nor this artifact review proves the whole H3 obligation or the Erdős 1052 root, supplies a stock upstream verdict, or records an upstream merge. Mathematical credit remains with the original Witeg/d425/324f/ced9 contributors and the f2f3 residual adapter; this session supplied the literal segmentation and verification work.

To reproduce receipt authentication in a fresh directory, retrieve the original artifact by its recorded ID, reconstruct `job-log.base64` from the preserved `job.log`, and supply `metadata.json` plus the adjacent source-review JSON to the preserved `reconcile.py`. The script verifies the existing native result without invoking Lean.
