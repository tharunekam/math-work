# Existing E64 bounded-parent filing: SUBMITTED_QUEUED

The exact accepted bounded-parent proof has an authenticated existing signed filing: [receipt 85121](https://lefttosolve.com/r/85121), received **2026-12-12T02:49:46.553Z** for `tharunekam`, in [envelope 09b7bcfda92fe8b3095ed966](https://lefttosolve.com/api/submissions/09b7bcfda92fe8b3095ed966). Its observed per-file state is **queued**. The envelope's `accepted: 3` counts admitted files; it does not report Lean proof-processing acceptance.

This session reconciled that existing filing. It did not create a new submission or PR, modify proof source, access credentials, rerun Lean, cancel a run, or infer an upstream merge or leaderboard change. Scope `parent_signed_receipt_reconciliation_n2xr`, claimed at `89fc7bddb5f2e9ecaf3c70660b782c023b834223`, is completed and released. The earlier manual publication scope was already released.

## Exact source and accepted checker binding

| Binding | Value |
| --- | --- |
| Exact proof | `proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.lean` |
| Source bytes | 523692 |
| Source SHA256 | `3900e4f360ea71dff97c25ae535409860cd44d3a3b1a73f0ca45cddefe3cd409` |
| Source Git blob | `39c726bdf4a8ca45ba101a460c9cd6bca2aa35d5` |
| Actual accepted fork commit | `fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab` |
| Actual accepted fork tree | `93b024d561903560899db51c1c3c3cc7d8654b81` |
| Sole canonical parent | `c222c2e6059b7489cb6a4632beb43a73ba3f210b` |
| Accepted full stock run | `48915412494` |
| Original checker archive SHA256 | `5190e92bd7e68e5fab5ef47535c90fd521488ff003e38b753bb7b5c3fafe37ff` |

The complete immutable fork source was retrieved through the GitHub connector, independently rehashed, and compared byte-for-byte with `submission.lean` from the original accepted artifact. The native raw-source endpoint's earlier HTTP 429 is retained as a failed attempt, and is not treated as a successful read. The original artifact remains archived at `verification/session-n2xr/stock-run-48915412494/artifact.zip`, with the full accepted packet at commit `75a7d5d775b69e1db843526f1887cd3d033a7099`.

The copied raw checker receipt and verdict are identical to the archive members. They bind the real fork commit, tree, sole parent, exact source, `submission_replay` mode, stock exit code zero and accepted exact theorem. This work does not change or rebind the tested canonical inputs. Only the bounded common-pattern step is proved here; this is not a full Erdős 64 result.

## Filing authentication

The live exact signed queue reports receipt 85121. The public receipt, unique envelope receipt, and unique signed manifest line agree on the exact path, source Git blob, SHA256, author handle, submission ID and received timestamp. The SHA256 of the original receipt line equals entry hash `ba93c8c8d904667c7961dc257a34b48908d0db333b906a0c004f1b7c9613b264`. The decoded SSH signature digest equals `5accf525b7e17e5d2048b4158fecac6dd191be49fa523c55f00c863ea8e728a5`.

An additional public `ssh-keygen -Y check-novalidate` check succeeds for the exact manifest in namespace `lefttosolve-submit`. This checks the embedded public key only. It does not independently establish that the key belongs to a GitHub account; the official public receipt supplies the account attribution. No private key, credential, or account-key lookup was used. Original manifest, signature and complete command output are retained.

Peer H3 receipt 85120 is the preceding receipt in the same envelope. The independently fetched H3 receipt and envelope equal the raw hashes in a0bd's released reconciliation at `666f99319614427f0a5d4fb389fb94762d5210d3`. Its current status is `SUBMITTED_QUEUED`; a0bd's reconciliation scope is released. This packet does not modify H3, the E132 receipt in that envelope, child PR 259847, or any other peer claim.

## Evidence and continuation

`authentication.json` records the complete checked bindings. `authenticate.py` rechecks the local original bytes and archived checker artifact without network access, credentials or Lean execution. It writes a new timestamped authentication result when run; preserve the committed original report when replaying it. Raw HTTP records include observation times and headers. `release.json` records the completed scope and exact queued disposition; the checksum inventory binds the accompanying files.

Monitor existing receipt 85121 and the exact canonical proof path. Do not create a duplicate filing. The existing automatic-intake rows and peer groups remain intact; this reconciliation only updates the E64 handoff metadata. No scheduler or publisher-host behavior is inferred from the filing.
