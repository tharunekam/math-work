# Independent Outer61 initial-stock acceptance review

Session: `sess-20261211-2304-n2xr`. Reviewer: `submission_review`.

**PASS: authenticated official acceptance, exit code 0.** The second reviewer read the original downloaded ZIP in place, independently verified every member against the original archive index, verified the previously independently fetched immutable worker and canonical inputs, and ran the already reviewed lexical diagnostics parser against the raw stock trace. No second download, checker run, source edit, or remote mutation occurred.

## Exact result and scope

The accepted target is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2`: the registered H2 level-45 finite prime-61 witness with state `(45, 61, 2, 33554432, {13, 19, 43, 61})`. This does not establish the full Erdős1052 conjecture or the neighboring branches.

The exact 457,496-byte source has SHA256 `e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978` and Git blob `89999144a3303ebbb0bb440a00663fa657407a03`. Reversing the sole `j<i` to `j < i` edit recovers all 457,494 original bytes and Git blob `1018955de219b5e505dde4a9f782dcdc01ff3a71`. All original credits, 2,926 certificate rows, imports, resource options, and final statement remain unchanged. The preserved source credits TheBarLab, W43, W36, W114, and W406.

## Execution and artifact bindings

| Item | Verified identity |
|---|---|
| Run / job / attempt | 48920464075 / 150458113884 / 1 |
| Immutable worker | `7f59ad0ef7d5c223701d106d873b8eb8fcfacaf4` |
| Canonical base | `2a355cce5381d07338e3db2c57fb89a00ec1f6b1` |
| Required registered import | `a85f570615805b4f734d39b1c2969d3d8f81d114` |
| Tested synthetic commit | `733f231a79178a3decb64039d8ebc37613913747` |
| Tested synthetic tree | `d94941f31bf289c3d16ca3fbecd4bd7170b8fa7f` |
| Artifact | 16594582666; 151,169 bytes |
| Original ZIP SHA256 | `24c46d49a05be4f78a7aef40e50761669b99d8a45cc4c40925b122d6621a8147` |
| ZIP index coverage | 23 regular members; all 22 other members indexed and verified |
| Frozen manifest SHA256 | `f9bf222e547a783e1d6f184bf6487f0d7cb842a7d276dc00c25eef7635c5731f` |
| Stock elapsed time | 1546.066787572 seconds, without canonical-prebuild retry |

The exact command was `bash -x tools/check.sh proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean /home/runner/work/math-work/math-work/results/verdict.json`, with working directory `/home/runner/work/math-work/math-work/checker`. All preliminary commands and the stock command exited zero. The original job-log receipt equals the archived receipt. All six trusted checker/catalog inputs are unchanged and linked to the pinned canonical trees.

## Guard, nonce, axioms, and warnings

The review reconstructed the generated source from the actual four-import header and pinned stock guard. The guard is inserted after original line 4, adds 127 lines, and yields the mapping threshold 131. The exact final guard, nonce, and axiom report occur at generated lines 4629, 4630, and 4631 in `OMASubmission_3980.lean`, all at column zero. The raw nonce is `OMA_AUDIT_8a5bc60188ea420c3d7f2a004b3f260f`. The axiom report contains only `Classical.choice`, `Quot.sound`, and `propext`.

The parser found ten raw messages with zero unparsed records: three information messages, zero errors, and seven nonfatal linter warnings. One module-docstring warning maps to original source line 6. Six unused `Finset.mem_insert` simp-argument warnings map to original lines 4217, 4316, 4376, 4396, 4446, and 4466. The review retains the complete original warning data and positions; it does not change accepted source bytes to silence them.

## Evidence and limitations

`independent-review.json` contains the complete checked identities, exact command, raw positioned messages, warnings, and result. `stock-parsed-independent.json` is this reviewer's fresh parser output. `review.py` is the executable read-only review. `SHA256SUMS.json` inventories the packet. The original ZIP and full first-review packet remain at `math-work/verification/erdos1052/session-n2xr/outer61-subset/stock-run-48920464075/`.

This is initial synthetic clean staging, authenticated through the immutable reviewed workflow and raw receipt. It is not an actual pushed submission-fork test. Fresh publication priority, clean-fork identity, and an accepted actual-fork replay are still necessary before publication. No PR, upstream merge, or leaderboard credit is claimed here.
