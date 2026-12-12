# Outer61 initial-stock artifact verification

Session: `sess-20261211-2304-n2xr`.

This is local inert verification support. It does not launch a workflow, download an artifact, modify a repository, or execute Lean. The candidate and stock checker remain unchanged.

## Frozen bindings

The exact candidate is 457496 bytes, SHA256 `e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978`, Git blob `89999144a3303ebbb0bb440a00663fa657407a03`, at source checkpoint `46c480cb69b9f9e9f25e2e6d4659c3038ca9d212`.

The manifest is 2583 bytes, SHA256 `f9bf222e547a783e1d6f184bf6487f0d7cb842a7d276dc00c25eef7635c5731f`, Git blob `ee408795319b637b8dbb091607b8db40d022f2a6`. Canonical base: `2a355cce5381d07338e3db2c57fb89a00ec1f6b1`.

`pins.json` contains exact workflow, driver, source, manifest, compiler, Mathlib, canonical prerequisite and all six trusted input identities. Its hash is frozen in `outer61_common.py`. `canonical-base-readbacks.json` is the independent reviewer's exact canonical tree/prerequisite readback. The stock checker and guard are independently read at the same canonical commit and rehashed.

## Initial staging mode

The approved workflow creates a synthetic clean commit containing one added proof. The initial receipt identifies that staged commit and tree. This packet checks that model and does not require or claim an actual publication-fork commit. A clean actual-fork replay remains a later publication gate.

## Dynamic diagnostic layout

`parse_stock_diagnostics.py` is byte-for-byte the previously audited H3/E64 parser, SHA256 `c401f36665d36ec4d230b0b3db4f9bb42f12e884483df4711c561afa49776ddb`.

The layout helper mirrors the pinned stock header scanner and reconstructs text without executing it. This source has 4500 newlines and four imports. The guard is inserted after line 4 and adds 127 lines, so correction begins at generated line 131. Appended guard, nonce and axiom commands occur at generated lines 4629, 4630 and 4631. At completion these are recomputed using the actual nonce and compared with the xtrace, JSON diagnostics and original source. No line offsets are copied from a different candidate.

Warnings remain visible in the independent review and do not override a successful official verdict. Rejected or fault receipts remain nonacceptance.

## Finite monitoring and archival procedure

After root supplies the activated worker, run and job, confirm them through immutable GitHub reads and populate a separate run binding. The template's null identities are deliberately rejected.

Poll the run/job coarsely, approximately once per minute. Do not wait more than 60 seconds in any blocking call. Retain relevant transitions and timestamps; do not create duplicate runs or restart resource-only failures.

At completion, retain the original ZIP unchanged, exact GitHub artifact metadata, run/job metadata, full raw job log, and immutable worker readbacks for the source, manifest, workflow and driver. Store them under `stock-run-<RUN>/`; use `audit/<name>-immutable-readback.json` for connector file objects. Preserve all raw ZIP members and their hashes. No archive content is executed.

Run these commands from this audit directory, substituting the confirmed run directory:

```sh
python3 authenticate_initial_artifact.py RUN/artifact.zip RUN/artifact-metadata.json RUN/archive --binding RUN/run-binding.json > RUN/archive-authentication.json
python3 parse_stock_diagnostics.py RUN/archive --expected-source-sha256 e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978 > RUN/stock-parsed.json
python3 review_initial.py RUN --binding RUN/run-binding.json > RUN/independent-review.json
```

The archive authenticator checks the GitHub ZIP digest, every regular member and complete original index, frozen source/manifest, command streams and authorized retry sequence, toolchain, unchanged trusted inputs, and exact official target. It extracts authenticated members even if a later receipt gate fails, retaining the original failure evidence.

The final review additionally requires immutable worker files, canonical tree linkage, the exact raw job-log receipt, and dynamically reconstructed guard/nonce/axiom positions. A successful workflow alone is insufficient. Acceptance is reported only when the unchanged official stock verdict accepts the exact proof and the provenance checks pass. Early failures without a complete stock receipt are preserved and reported as incomplete verification.

No upload, branch mutation, publication, PR, merge or leaderboard credit follows automatically from these local scripts.
