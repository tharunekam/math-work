# Row695 ZIP authentication

**PASS.** Artifact 16728806538 for run 49239669704, attempt 1, job 151482867188 was actually downloaded and read.

- ZIP: 4,328,900 bytes; SHA256 `59b5aa09dc07e8feb57e573363c01bd9901e8e3fcd27ee576cfc368e92b25e38`, equal to both GitHub API metadata and the upload log.
- All 330 members have unique safe regular paths, valid CRC32 values and independently computed SHA256 values.
- All 258 reconstructed text receipt files match their ZIP member bodies exactly.
- All 33 copied input sources match the frozen source commit `3facff8f70077d3a5ac541b9c8a365f66420e609`, including their SHA256, Git blob SHA1 and byte counts.
- All 31 generated native objects match the sealed object manifest. The exact object set is present and no server/private sidecars exist.
- The two build-source copies, verifier body, finalized request and runtime setup records match their reviewed bindings.
- The complete SDK inventory document contains 7,496 entries and hashes to `9ddaccf79b17a34fc3f8a24dd251733685b2e575c75e3ee5f3008635ed3422f7`.

## Exact verification boundary

The actual ZIP and all 330 member bodies were downloaded and read. The 33 copied input sources, 31 generated native project objects, two build-source copies and verifier source are inside this ZIP and their bytes were independently hashed. The complete 7,496-entry SDK inventory document is also inside this ZIP and its document bytes were independently hashed; the SDK release archive and SDK object/binary payloads themselves are outside this ZIP. Those external runtime payloads remain bound by the reviewed producer checksum checks and the sealed inventory, and were not independently downloaded or rehashed during this artifact review. No Lean execution or workflow rerun was performed.

The complete member hash manifest is in `zip-authentication.json`. The full SDK inventory document and runtime setup receipts are retained in `artifact-text/`. The compressed ZIP remains at the local analysis path; it is not duplicated in the Git receipt commit. GitHub retains the original artifact with its authenticated digest.
