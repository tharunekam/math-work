# Outer61 actual-fork stock acceptance: second independent review

**PASS_AUTHENTICATED_ACTUAL_FORK_STOCK_ACCEPTANCE.** The official unchanged stock checker returned `accepted`, exit code 0, after 1,256.694420818 seconds. This second review independently authenticated the original artifact and parsed its raw trace. The single actual-fork replay was not retried.

## Exact bindings

| Item | Verified value |
| --- | --- |
| Session | `sess-20261211-2304-n2xr` |
| Run / job / attempt | `48924923529` / `150472963785` / `1` |
| Worker | `cef3d622e457234987c04b8fdce783efdab7878f` |
| Repository | `tharunekam/open-math-agents` |
| Actual tested fork commit | `5dd8a0aba524b192d578bdd835a4765744977a53` |
| Actual tested tree | `05ca1320b99e68e147e58d29acb07ae4dd801ed0` |
| Sole canonical parent | `3a940323db2da627117089ffd0895be86517d379` |
| Full canonical tools tree | `83f9c965455be41ed173b8ee5ab2ce9eae341a31` |
| Artifact ID | `16595169897` |
| Original ZIP | 152,826 bytes; SHA256 `9f96f510a027d24b2df06a54a47d60ef41f8b7cb9c09d5195da6e6d398020fae` |
| Raw receipt SHA256 | `ca9ebefa13155ccf584ff4295c07b56dc0bf7e80a948a99fba5823857e6093f5` |
| Source | 457,496 bytes; SHA256 `e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978` |
| Source Git blob | `89999144a3303ebbb0bb440a00663fa657407a03` |
| Registered prerequisite Git blob | `a85f570615805b4f734d39b1c2969d3d8f81d114` |

All 25 ZIP members and all 24 indexed members were independently verified against the original bytes and extracted files. The immutable worker's workflow, driver, manifest, and source were independently fetched and checked. The replay requires `submission_replay` mode and exact, identical before/after fork bindings, with one added proof and no changes to the canonical tools/catalog. The authenticated immutable runner also enforces exact regular-file mode `100644` before stock execution; this report does not claim that the earlier optional API proof-subtree request succeeded.

The source is byte-for-byte equal to the accepted initial run 48920464075 and the immutable source checkpoint. Reversing the sole `j<i` to `j < i` repair recovers the original source bytes. All 2,926 certificate rows and the original credits, imports, options, and final statement remain unchanged.

## Actual command and raw diagnostics

The recorded command was `bash -x tools/check.sh`, followed by the exact registered proof path and `/home/runner/work/math-work/math-work/results/verdict.json`. Its working directory was `/home/runner/work/math-work/math-work/checker`. The complete argument vector, command exit codes, stream hashes, and raw job-log receipt equality are recorded in `independent-review.json`.

The raw parser found **zero errors, seven nonfatal warnings, and three information messages**, with no unparsed records. The warnings are one existing module-docstring warning at source line 6 and six existing unused `Finset.mem_insert` simp arguments at lines 4217, 4316, 4376, 4396, 4446, and 4466. They are retained in full rather than suppressed.

The verifier reconstructed the actual generated source from its 4,500 original lines and four imports. The injected guard is at line 4629, the nonce at 4630, and the final axiom report at 4631, all at column 0. The runtime nonce is `OMA_AUDIT_e24a8ebd46d763c5dea722cec401ed3e`. The exact `OMA.solution` report contains only `propext`, `Classical.choice`, and `Quot.sound`.

Lean is version 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Formal Conjectures is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`.

## Scope and preservation

The accepted statement is the registered H2 finite prime-61 witness with state `(45,61,2,33554432,{13,19,43,61})`. This is not a proof of the full Erdős 1052 problem. No upstream PR, merge, or leaderboard credit is asserted by this evidence packet.

`review.py` ran once against the existing original ZIP and frozen metadata. It did not poll or download the run, rerun Lean, execute submitted source or trace text, modify the source, or mutate remote ownership. `stock-parsed-independent.json` retains the independent raw parser result. `review-adaptation.patch` documents the prepared actual-fork extension of the successful initial reviewer. `SHA256SUMS.json` indexes all other files in this frozen review packet.
