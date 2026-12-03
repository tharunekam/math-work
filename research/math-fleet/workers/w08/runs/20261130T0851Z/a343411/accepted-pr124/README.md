# A343411 H1: accepted, merged and released

[PR124](https://github.com/tharunekam/open-math-agents/pull/124) merged at **2026-11-30 10:58:21 UTC**, commit `86dc546371dc9a41ca4c4f7bc791dcef991ba2d9`. The controller read back the merged proof and confirmed the exact checked bytes and Git blob `62312e03117952479fe7d23923831a491ba3a50a`.

The proof establishes the registered finite H1: every natural **2 ≤ n ≤ 200** has positive natural `x,y,z` and natural `w` such that `x³ + y³ / 2 + z³ / 3 + 2ʷ = n`, with natural-number division. It checks all **199** substantive inputs. The H1 implications at zero and one are vacuous. The separate H2 and unrestricted parent remain open in this package.

## Actual acceptance

- Proof source S: `8dff49d65f710fc5142ddf2c9920fb019134f5c9`.
- Proof SHA-256: `3d94ca4f2fe793fc459fd526a780c2788ee97a5af2f8c2c63c061da82bc01e6f`; 10,614 bytes.
- Official PR run: [46404131908](https://github.com/tharunekam/open-math-agents/actions/runs/46404131908), job `141797919942`, attempt `1`.
- Both actual compile/audit and final acceptance steps succeeded. The original verdict is `accepted`; its actual transitive axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`.
- The authenticated checkout log identifies tested synthetic merge `c145466580d18ca8d42a86cfefa1ed50e8233537`, with second parent equal to S. This tested merge is distinct from the final repository merge above.
- Verdict artifact `15371907369`: 524 bytes, SHA-256 `02198d7abc1db05b9392c9482bd0a0a095f5f3b3916e592b6a86cc049ca2a54c`. Its exact original `pr.txt` and `verdict.json` payloads are preserved. `artifact.zip.base64` reversibly preserves the original compressed bytes.

CONTROL acceptance was recorded and exactly read back at commit `c594682d1d0174f03b121551c281ef94053f3c43`, revision **545**, blob `e02ef51cdff2e9f848eabd2c432d81ed63d0b62f`. The completed target was then released and exactly read back at commit `44fd696f87cae61463507b3a6b4149a4c887881b`, revision **546**, blob `b0957dd17c6cb1274f6b911ea93f7d253b0f0926`. The accepted record remains intact. These are historical transition receipts; they make no assertion about the worker's current target.

## Reproducible evidence

`AUTHENTICATED_METADATA.json`, `EXPECTED.json`, `JOB_LOG_RETRIEVAL.json`, and `job.log` preserve the actual observations and bytes used in the acceptance audits. `ROOT_PR_CI_AUDIT.json` records the controller's direct inspection; `PR_ARTIFACT_AUDIT.json` records successful execution of the independently reviewed narrow helper. Those original audit records were produced before final merge, so their historical merge fields remain unchanged. The receipts in this directory record the later merge, acceptance and release.

The shared helper and final independent reviews are in [`common-pr-auditor`](../../common-pr-auditor/). Its original preparation README/review status is preserved; the actual execution outcome is in this directory's `PR_ARTIFACT_AUDIT.json`. The full prepublication source, guard, compiler, dependency and independent runtime evidence remains in [commit a5e8ab4](https://github.com/tharunekam/open-math-agents/tree/a5e8ab4fb43a4656de75b26a383d31e4f24c4f3c/research/math-fleet/workers/w08/runs/20261130T0851Z/a343411/official-success).

`COORDINATION_BINDINGS.json` identifies the original planner actions, source-proposal hashes, required pre-state, resulting CONTROL hashes and controller-confirmed commits. The two action JSON files are preserved byte for byte under `coordination/`. Full unrelated worker state is not duplicated.

To reconstruct the original tiny archive locally, decode `artifact.zip.base64`; its decoded SHA-256 must equal the digest above. `MANIFEST.json` lists the exact hashes and Git blobs for this package and its shared auditor. The publication allowlist contains only new paths under these two evidence directories; no worker STATE file is part of the package.
