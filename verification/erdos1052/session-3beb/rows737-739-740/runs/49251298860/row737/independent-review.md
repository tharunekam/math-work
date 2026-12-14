# Row737 independent receipt and artifact review

**PASS:** the exact ordinary row at index 274, base 10597, passed the pinned native gate in [run 49251298860](https://github.com/tharunekam/math-work/actions/runs/49251298860), attempt 1, [job 151521773824](https://github.com/tharunekam/math-work/actions/runs/49251298860/job/151521773824).

## Verified native result

The terminal log contains all **77 successful commands** in dependency order: **38 strict Lean compilations**, **38 kernel replays**, and the version check. The first kernel replay starts fresh and covers the core imports; every remaining project dependency is checked before its importer. The 31 segment modules, data, initial cursor, assembly, three foundation modules and independently written literal contract guard produce exactly **38 sealed objects**. Every stderr stream is empty and every stop/monitor field is null. The longest stage was **48.441 seconds**; the largest sampled process tree was **1,704,776 KiB**, within the 300-second/3500-MiB limits.

The reconstructed final result has SHA256 `ed888bad89cc2270881af535a9512cb9c41156c430ed59a22b93e585a2a27b0c` and agrees exactly with the raw `E1052_RESULT` line. All **337 text chunks** reconstruct **314 files** with exact indices, sizes, canonical Base64, UTF-8 and SHA256 checks. Raw stage lines, per-stage receipts and the final report agree exactly. Command arguments, working directories, import closure, reservations and stream digests were independently checked.

All **40 input files** match frozen source `df37b2cf4d255edbd20ee3d17c3d5435f4847b7a`. The root-qualified literal guard verifies the original `E1052H3Ced9.Remaining.Ordinary10597.position`, `.accepted` and `.closed` types. Position uses only `propext`; accepted and closed use only `propext`, `Classical.choice` and `Quot.sound`.

## Artifact and archive authentication

Artifact **16734176117** was actually downloaded: **4,457,976 bytes**, SHA256 `a9d1983267bb69fa0fa83549e0281c2ecbdcc2e5d9912fcae72e08ad0534b3ef`. Its size and digest match the GitHub API and upload log. All **400 members** have verified CRC32 and SHA256 values, safe unique regular paths, and the exact expected set. All text files, copied inputs, sealed objects, build-source copies, verifier, finalized request and setup records match their bindings.

Every **320 ZIP-derived archived file** has a direct entry in `archive-zip-member-map.json`. The map explicitly includes `artifact-text/sdk-objects.json` and the CR-bearing runtime log. Transport uses `read_bytes().decode('utf-8')`, retaining original bytes; immutable archive digests are checked independently of upload envelopes.

The actual ZIP and all 400 member bodies were downloaded and read. The 40 copied input sources, 38 generated native project objects, two build-source copies and verifier source are inside this ZIP and their bytes were independently hashed. The complete 7,496-entry SDK inventory document is also inside this ZIP and its document bytes were independently hashed; the SDK release archive and SDK object/binary payloads themselves are outside this ZIP. Those external runtime payloads remain bound by the reviewed producer checksum checks and the sealed inventory, and were not independently downloaded or rehashed during this artifact review. No Lean execution or workflow rerun was performed.

## Scope and provenance

This accepts one exact row triple under Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Source, audit, verifier, runtime and request pins are listed in `independent-review.json`. The producer's `historical_claim_commit` field carries the original source commit; this session's actual ownership claim is `324f646d32f5d9dfe3d9f27de49d01371ef1cf60`.

The enclosing H3 proof and upstream theorem remain outside this row verdict. No Lean rerun, workflow rerun, shared-state mutation or upstream checker execution was performed by this reviewer. All exported text, raw job logs, API metadata, SDK inventory, ZIP-check inputs and member hashes are retained. The binary ZIP remains in the authenticated GitHub artifact and local analysis directory.
