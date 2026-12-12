# Outer61 independent source and inert-harness review

Status: PASS_INDEPENDENT_SOURCE_AND_INERT_HARNESS_REVIEW_FULL_STOCK_PENDING.

Reviewer: submission_review. Session: sess-20261211-2304-n2xr.

The candidate and proposed stock harness pass this independent pre-execution review. The full candidate has not been executed or accepted by this review. Only the registered level-45 prime-61 H2 witness is in scope; this is not a proof of the full Erdős1052 problem or the other registered branches.

## Source and scope

The immutable original has 457494 bytes, SHA256 2b09476db38312d3d2919c0f444b5205c4c10165fa9211e4e1a46447f8440d52, and Git blob 1018955de219b5e505dde4a9f782dcdc01ff3a71. The candidate has 457496 bytes, SHA256 e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978, and Git blob 89999144a3303ebbb0bb440a00663fa657407a03.

The sole change is insertion of two spaces at source line 648 / original byte offset 279689, changing j<i to j < i. Reversing that exact edit recovers every original byte. All 2926 ordered certificate definitions c0 through c2925 are unchanged. The 185 dictionary and record-array declarations are also identical (246724 bytes; SHA256 8b8bb64193336655de1a59fbfa60f76707b5e64261a750f656fb1056aafd4877). The original TheBarLab, W43, W36, W114 and W406 credits, four imports, OMA.solution signature, and 48 original resource-option lines are preserved. No resource option was added.

Source checkpoint 46c480cb69b9f9e9f25e2e6d4659c3038ca9d212 has sole parent 83aa8be71749acf751e945b651c651b00fc86bf9 and tree 7da7eb65a81483b3015abee10f9c163843026054. The immutable comparison shows 34 added owned paths only. Independently fetched remote candidate bytes exactly equal the local candidate, and the remote original differs by that same two-space insertion only.

The independently fetched canonical prerequisite is Git blob a85f570615805b4f734d39b1c2969d3d8f81d114, 15097 bytes, SHA256 543d1364b0a4daab0a494fbdac997ac45070211c92eb01c2adbbc0e1f04d5d25. Its H2 has the exact witness parameters (45, 61, 2, 33554432, {13,19,43,61}).

## Harness and canonical bindings

The baseline was independently fetched from accepted initial H3 worker 01f61a3ec7760ca9c152e8256fcc4c68662c863b, run 48907726964. Applying only the documented names and owned paths reproduces the entire proposed workflow exactly. The driver changes only its manifest path; its normalized Python AST is identical, including all 15 assertions. Its repository-root resolution remains parents[4], which is correct for the new path. All three embedded Python blocks parse, and the workflow's trigger paths remain scoped to the owned Outer61 files.

The final workflow is 7123 bytes / SHA256 9ac6a77f242937f475ce27392fe358b5f85ff7b4c23ed728701f88e9fd3a968f / Git blob 0a744b320fab38d63bc666b279a32e9f056ee906. The driver is 5263 bytes / SHA256 18d8b6e5dc710c8d50a57220eaaa4e812b83f615004dc16372c3cf743c7ecda5 / Git blob 7e21f8b02d6987aa26c24b6fe582a63e30bd3883. The final manifest is 2583 bytes / SHA256 f9bf222e547a783e1d6f184bf6487f0d7cb842a7d276dc00c25eef7635c5731f / Git blob ee408795319b637b8dbb091607b8db40d022f2a6. Its only change from the functional draft is the independently verified source_checkpoint field.

Canonical base 2a355cce5381d07338e3db2c57fb89a00ec1f6b1 binds root d5ee09845cc788b23dadfc099ad1dc39832e0bc4, tools 83f9c965455be41ed173b8ee5ab2ce9eae341a31 and data 5830d85bc1e58a2bf0ed553f725d1fe3efd1589d. All six critical checker/catalog blobs and the exact prerequisite match independent readbacks. The target proof path is absent at that base. Lean 4.33.1, its release checksum and commit, the formal-conjectures commit and Mathlib commit remain pinned.

## Stock and artifact semantics

The harness retains the exact stock invocation through bash -x tools/check.sh, Git-source mode, source size/hash checks, one-added-proof staging gate, canonical before/after identity checks, and the requirement for exit zero plus an official accepted proof verdict for the exact target and file. The limited import-prebuild retry retains its original fault-only condition and a 3600-second timeout. The 160-minute job timeout, 524288-byte proof cap, 12-GiB swap and 60-day artifact retention are unchanged.

It archives the full mathematical source, final manifest, tested commit/tree/proof blob, full stdout/stderr for every driver command, exact command exits/durations/stream hashes, official verdict and raw receipt. Indexing and artifact upload execute even after a failed check. The archive index records each result file's path, byte count and SHA256.

This is an initial canonical staged-submission harness. It does not claim an actual-fork replay or completed mathematical acceptance. The later artifact review must bind the actual run/job/worker and all ZIP/index/source/manifest/receipt/command/trusted-input bytes. This source has four imports and 4500 source lines: guard insertion, nonce and axiom-diagnostic positions must be reconstructed from those actual bytes and raw stock trace, with no inherited H3 or E64 offsets. Optional prebuild files must match the preserved official import fault and the actual command sequence.

## Files

independent-review.json is the concise final decision. source-review.json and harness-review.json contain the detailed checks. canonical-base-readbacks.json, canonical-prerequisite.json, immutable-provenance.json and source-checkpoint-readback.json retain independent bindings. The three baseline files were fetched from the accepted immutable H3 worker; the three proposed files are exact snapshots of the final inert proposal. The two review scripts perform only local verification and create these review records; they do not execute Lean or launch the workflow. SHA256SUMS.json inventories the frozen packet.
