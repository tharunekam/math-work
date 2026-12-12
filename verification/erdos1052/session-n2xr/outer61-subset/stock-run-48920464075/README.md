# Outer61 accepted initial stock verification

Session: `sess-20261211-2304-n2xr`.

The unchanged official stock checker accepted the exact registered Outer61 H2 proof with exit code 0. This packet records initial synthetic clean staging; it does not claim an actual publication-fork replay, upstream PR, merge, or leaderboard credit.

## Frozen result

- Run: `48920464075`; job: `150458113884`; worker: `7f59ad0ef7d5c223701d106d873b8eb8fcfacaf4`.
- Canonical base: `2a355cce5381d07338e3db2c57fb89a00ec1f6b1`.
- Synthetic tested commit: `733f231a79178a3decb64039d8ebc37613913747`; tested tree: `d94941f31bf289c3d16ca3fbecd4bd7170b8fa7f`.
- Exact source: 457496 bytes; SHA256 `e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978`; Git blob `89999144a3303ebbb0bb440a00663fa657407a03`.
- Source checkpoint: `46c480cb69b9f9e9f25e2e6d4659c3038ca9d212`. The sole edit remains two spaces around the one offending less-than token; all 2926 certificate rows and the complete original proof statement, data, options and credits are preserved.
- Frozen manifest SHA256: `f9bf222e547a783e1d6f184bf6487f0d7cb842a7d276dc00c25eef7635c5731f`; Git blob: `ee408795319b637b8dbb091607b8db40d022f2a6`.
- Stock command duration: 1546.066787572 seconds. No prebuild retry was used.
- Raw receipt: 7249 bytes; SHA256 `895d63537fcf9c13f97f4286c6e53f27a200b0976596232b150372b3fe04463d`; Git blob `1200249933d760faa867fc4999c0ac3e38f9407c`.

## Complete original evidence

The original GitHub artifact `16594582666` is preserved as `artifact.zip`: 151169 bytes, SHA256 `24c46d49a05be4f78a7aef40e50761669b99d8a45cc4c40925b122d6621a8147`, Git blob `14f59c4f7365be629d4e56f184d6537894f8d80f`. Its digest and size exactly match the run-specific GitHub metadata. All 23 regular ZIP members are retained, including the original index covering the other 22 members. All members are also extracted under `archive/`; every member's size and SHA256 was verified before use. Total expanded bytes: 1344553.

The packet retains complete raw command streams, the submitted source, receipt/verdict, manifest, trusted inputs before and after, toolchain streams, synthetic Git identities, completed run/job metadata, and full original job log. The job-log receipt equals the archived receipt. The original job log is 69933 bytes, SHA256 `d50f2f3af019bc30151c5b587d52d0dbb22ac61d9d151361090699f7ea4f2c61`.

`audit/` contains the frozen verifier code, immutable activated source/manifest/workflow/driver readbacks, direct canonical input bindings, and the independent static support review. `second-review/` contains the independent terminal review, its separately parsed diagnostics, reproducible review script, and original index, copied without changing any bytes.

## Diagnostics and exact statement audit

There are zero errors, seven nonfatal warnings and three information messages. One warning concerns module docstrings and six concern unused `Finset.mem_insert` simp arguments at original source lines 4217, 4316, 4376, 4396, 4446 and 4466. The source remains unchanged; these warnings were not hidden, disabled or relabeled.

The four-import source has 4500 newlines. Independently reconstructing the stock insertion gives insertion after line 4, 127 inserted lines, correction threshold 131, and exact guard/nonce/axiom lines 4629/4630/4631. The unique position-bound statement guard succeeds for the exact registered target. The nonce and axiom report agree with the raw stock trace. The reported dependencies are precisely `Classical.choice`, `Quot.sound` and `propext`, with no dependency outside the unchanged stock allowlist.

Both artifact reviews authenticate official stock acceptance. Their reports preserve all warnings and distinguish this synthetic staging run from the later actual-fork publication gate. The original source and checker are not modified by this packet.
