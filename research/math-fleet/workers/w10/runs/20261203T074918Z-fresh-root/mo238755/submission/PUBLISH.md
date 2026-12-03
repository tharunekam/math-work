# MO238755 — complete accepted disproof, publication handoff

## Verified result and current boundary

The entire original target is disproved, not a reduction or special-case helper. `OMA.disproof : ¬ (type_of% @OMA.S_mo_238755.main)` supplies a three-dimensional smooth metric and boundary-compatible harmonic map whose singular set contains an open ball. The boundary data extend to a global smooth shear with determinant one.

The unchanged canonical `tools/check.sh` accepted the exact file with exit code 0 in https://github.com/tharunekam/math-work/actions/runs/47088668887. Its final nonce-bound axiom audit contains only `propext`, `Classical.choice`, and `Quot.sound`. Independent mathematical, source-binding, and original-receipt reviews passed. This establishes full formal correctness under the registered statement. No upstream PR or merge has been observed, and no cash prize is verified.

## Exact inputs and durable evidence

Accepted archive commit: `5f2eead0fcd0e85a860d60d64095137022077aa9` in `tharunekam/math-work`, branch `research/math-fleet/w10`.

- Proof: `research/math-fleet/workers/w10/runs/20261203T074918Z-fresh-root/proofs/mo-238755.lean`; 20,223 bytes; SHA-256 `45dc6b72eb110f162c7327f054620e870be08bd44ded26292b8d612cb2e69cad`; Git blob `47b7530562cc6143bca712de7c2a3b0b45bd3006`.
- Registered prerequisite: `statements/mo-238755.lean`; SHA-256 `203232eefcd8f0e2b8ee461ed326515146342e873e057d03efc1de82aabcd8cf`; blob `84bedaf564ebf24bd471ca6b1e8c10fd9d7759fd`; already merged by registration PR120660.
- Official checker revision: `b14f6cfb60476ab668808923182cd476d38c7a5a`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`; Lean 4.33.1.
- Evidence directory: `research/math-fleet/workers/w10/runs/20261203T074918Z-fresh-root/mo238755/verification/official-1/`. Preserve its original `artifact.zip`, `verdict.json`, `inputs.json`, `independent-official-audit.json`, and all original members.
- Original ZIP SHA-256: `86bb5c521faff358a7ec2a7469a85a591b60eee62baf699b622f8d25f550a116`; original verdict SHA-256: `a16b24551bb406aa22af56c4f25fa2074661bf13d4cecb9a1a57017899f540b5`.

The `MATHEMATICAL_PROOF.md` beside this submission directory describes the exact checked construction. `PR_BODY.md` is the prepared batch description, with proper attribution to Jin–Kazdan and the statement author. The standalone preparation helper `prepare_mo238755.sh` only stages and hash-checks bytes; it performs no remote writes.

## Publication state

Intended fork: `tharunekam/open-math-agents`.
Intended branch: `math-fleet/proof/0855f33ef33623a79b13fe37b5877215d1dccbf87ab647190b515a69c33fbc2d`.
Target: one `[batch]` PR into `lefttosolve2/open-math-agents:main`, containing only `proofs/mo-238755.lean`.

Prepared clean base `8a9deb64c6b0588e487b7aab2bd3f32ac274c8d9` had identical checker/catalog/statement inputs and no root proof. Its expected one-file tree is `a100062cea413968ad6985c4faaa41fd24afa0ff`. This is a locally computed tree, not a confirmed fork commit. The source verification run's research commit is `b4ca41b95cb5230cc181be637eea5552d4c6f488`; do not misreport it as a submission head.

Fork tree/blob writes timed out; tree readback timed out; create-commit and create-branch calls returned internal errors. Exact fork ref lookups returned404 and exact all-state upstream head-PR queries returned empty. Native `gh` is unauthenticated in this session. The connected browser could not navigate to GitHub; no browser mutation occurred. See `PUBLICATION_ATTEMPTS.json` and newer readback receipts before retrying.

## Concrete CLI publisher sequence

1. Read current `AGENTS.md`, `FLEET_SETUP.md`, CONTROL on `math-fleet-control`, and the latest w10 state. Respect live leases and current generations. Do not override another publisher or restart an archived paused task.
2. Reconcile exact intended fork branch and all-state upstream PRs for that branch; check exact-path earliest pending work and specialized all-state ID/path searches. Reuse a matching PR. Refresh upstream main and confirm the canonical prerequisite and absence of a competing proof.
3. In an isolated clean checkout based on that upstream main, run the supplied preparation helper with the exact accepted proof as its local source. The helper verifies both source and prerequisite hashes and preserves conflicting files. Keep the fork's Actions disabled and research artifacts in math-work.
4. Run unmodified `tools/check.sh proofs/mo-238755.lean <receipt-path>` with the pinned prerequisites. Commit only the proof file, bind the actual clean commit SHA to exact checked bytes and canonical inputs, and verify the complete diff contains that one path. Preserve the original receipt; never relabel a research SHA as the submission SHA.
5. Record exact-head official evidence and the independent review through the unchanged fleet planner, then obtain its publication intent. Push the clean commit to the intended branch and create one `[batch] 1 file: full disproof of mo-238755` PR with `PR_BODY.md` and base `main`. After any timeout, query the exact branch and PR before retrying. Honor rate-limit/backoff responses.
6. Record `submitted` only after the real PR and matching head are observed. Follow actual upstream checks/review. Record `accepted` only after observed upstream acceptance and canonical landing of these proof bytes; save original CI and merge receipts. Release only the current run's leases and pause the dedicated continuation task once completion is recorded.

An hourly continuation task titled “Publish verified harmonic proof” was created for this exact completed proof. It must not duplicate a live publisher, change other automations, or claim a merge from the hosted research checker alone.
