# Row710 independent receipt and artifact review

**PASS:** the exact ordinary row at index 354, base 12589, passed the pinned native gate in [run 49245357905](https://github.com/tharunekam/math-work/actions/runs/49245357905), attempt 1, [job 151501787373](https://github.com/tharunekam/math-work/actions/runs/49245357905/job/151501787373).

## Verified native result

The terminal log contains all **69 successful commands** in the required dependency order: **34 strict Lean compilations**, **34 kernel replays**, and the version check. The first kernel replay starts fresh and covers the core imports; every remaining project dependency is checked before its importer. The 27 segment modules, data, initial cursor, assembly, three foundation modules and independently written literal contract guard produce exactly **34 sealed objects**. No stage exceeded 300 seconds or 3500 MiB. The longest stage was **61.856 seconds**; the largest sampled process tree was **1,703,296 KiB**. Every stderr stream is empty, and all stop/monitor fields are null.

The reconstructed final result has SHA256 `91add10fc6821697053d1d431dd67c3f73d10310eeaf44cf1b7a215050e3d6b1` and agrees exactly with the raw `E1052_RESULT` line. All **301 text chunks** reconstruct **282 files** with exact indices, sizes, canonical Base64, UTF-8 and SHA256 checks. The raw stage lines, per-stage receipts and final report agree exactly. Command arguments, working directories, import graph, reservation records and stream digests were independently checked.

All **36 input files** match frozen source `2312f9a7bcd3328bc75be8c90b0eb0c343f15e9f`. The literal root-qualified guard verifies the original `E1052H3Ced9.Remaining.Ordinary12589.position`, `.accepted` and `.closed` types. Position uses only `propext`; accepted and closed use only `propext`, `Classical.choice` and `Quot.sound`. No additional axiom is present.

## Artifact authentication

Artifact **16731113754** was actually downloaded: **4,304,354 bytes**, SHA256 `56aefded42f9304a27b660bfb618a9da73f6c570aed13b69f75f3d601905994f`. Its size and digest match the GitHub API and upload log. All **360 members** have verified CRC32 and SHA256 values, safe unique regular paths, and the exact expected member set. All reconstructed text files, copied inputs, sealed objects, two build-source copies, checker source, finalized request and setup records match their reviewed bindings.

The actual ZIP and all 360 member bodies were downloaded and read. The 36 copied input sources, 34 generated native project objects, two build-source copies and verifier source are inside this ZIP and their bytes were independently hashed. The complete 7,496-entry SDK inventory document is also inside this ZIP and its document bytes were independently hashed; the SDK release archive and SDK object/binary payloads themselves are outside this ZIP. Those external runtime payloads remain bound by the reviewed producer checksum checks and the sealed inventory, and were not independently downloaded or rehashed during this artifact review. No Lean execution or workflow rerun was performed.

## Scope and provenance

This accepts one exact row triple under Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The source, construction audit, verifier and runtime pins are listed in `independent-review.json`. The producer's field named `historical_claim_commit` carries the original source commit; this session's ownership claim is `1494f883c8b863f42452f6ae4520ae830ae8cb77`.

The enclosing H3 proof and upstream Erdős1052 theorem are outside this row-level verdict. No independent Lean rerun, workflow rerun, shared-state mutation or upstream checker execution was performed by this reviewer. The receipt commit retains every exported text file, the raw job log, API metadata, complete SDK inventory document, ZIP-check inputs and all ZIP member hashes. The binary ZIP remains in the authenticated GitHub artifact and the local analysis directory.
