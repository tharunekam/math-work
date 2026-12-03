# A352632 H1: accepted, merged and released

[PR125](https://github.com/tharunekam/open-math-agents/pull/125) merged at **2026-11-30 11:07:29 UTC**, commit `928164636c735a5132ef08cec16ae0d8703d8386`. The controller read back the merged proof and confirmed the exact checked bytes and Git blob `93cbf7a9a8f14fc1a6b31c00e1259b0473c910de`.

The proof establishes the registered finite H1: for every natural **1 ≤ n ≤ 200**, there exist natural `a,b,c,d` with `a > 0` and `(a+b)(a+2b)+c⁴+2d⁴=n`. It checks all **200** substantive inputs. The H1 implication at zero is vacuous. The separate H2 and unrestricted parent remain open in this package.

## Actual acceptance

- Proof source S: `d98a7773040110c6919231dd0a0d5f8b86dfcd6a`.
- Proof SHA-256: `c601888ba2ab0c390f4d023c885794ffaeda629ca6eeae4a1d26f046b5d0c258`; 10,641 bytes.
- Official PR run: [46405668760](https://github.com/tharunekam/open-math-agents/actions/runs/46405668760), job `141803239500`, attempt `1`.
- Both actual compile/audit and final acceptance steps succeeded. The original verdict is `accepted`; its actual transitive axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`.
- The authenticated checkout log identifies tested synthetic merge `cdb8ade6deefcb302a21561ed10b0ab85d8ef0c2`, with second parent equal to S. This tested merge is distinct from the final repository merge above.
- Verdict artifact `15371933954`: 525 bytes, SHA-256 `f6cb6a904087a50fda7300a22ddfe73417cd8f92883ada9b328e470dbee928bf`. Its exact original `pr.txt` and `verdict.json` payloads are preserved. `artifact.zip.base64` reversibly preserves the original compressed bytes.

CONTROL acceptance was recorded under worker generation **5**, target generation **2**, then exactly read back at commit `d86794672477a11fa11947512f1d54283d6ef6ea`, revision **556**, blob `a14ccdec2474c36f4ca925d073cd64dbd668cf3c`. The completed target was released and exactly read back at commit `059717ef121969ad085d553e37d52d596c9ad405`, revision **557**, blob `d271a30c2393235e40af81d3f6083edabfd8867d`. The accepted record remains intact. These historical transition receipts make no assertion about the worker's current target.

## Reproducible evidence

`EXPECTED.json` preserves the authenticated PR/run/job/artifact/synthetic-merge metadata used by the auditor. `JOB_LOG_RETRIEVAL.json` and `job.log` bind the actual checkout bytes to that job and first attempt. `PR_ARTIFACT_AUDIT.json` records successful execution of the independently reviewed narrow helper. That original audit was produced before final merge, so its historical merge-status field is preserved. The receipts here record the later merge, acceptance and release.

The shared helper and final reviews are in [`common-pr-auditor`](../../common-pr-auditor/), supplied by the companion A343411 completion package; they are not duplicated here. Its original preparation README/review status is preserved, while this directory's audit records actual successful use. The full prepublication source, guard, compiler, dependency and independent runtime evidence remains in [commit a5e8ab4](https://github.com/tharunekam/open-math-agents/tree/a5e8ab4fb43a4656de75b26a383d31e4f24c4f3c/research/math-fleet/workers/w08/runs/20261130T0851Z/a352632/official-success).

`COORDINATION_BINDINGS.json` records original planner action hashes, source-proposal hashes, required pre-state, resulting CONTROL hashes and controller-confirmed commits. The two action JSON files are preserved byte for byte under `coordination/`; unrelated worker state is not duplicated.

Decode `artifact.zip.base64` to reconstruct the original tiny ZIP and compare its digest with the value above. `MANIFEST.json` lists this package's exact hashes and Git blobs. Every publication entry is a new path below this target's accepted-PR directory. No worker STATE or shared-auditor file is included.
