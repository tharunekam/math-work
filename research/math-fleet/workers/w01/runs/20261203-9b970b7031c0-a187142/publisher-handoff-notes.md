# A187142 automatic publisher handoff

The template is an unfinished coordinator action. Its null fields keep it unusable until the accepted verdict and independent review exist. The candidate is the 143,373-byte proof at math-work commit `20d5767835e385ccebc3058a6dff796a5099135d`. Its Git blob is `00b446fc0e65399c8ab9ae11630b60a35da1c85f`, and its SHA-256 is `9adf7b52faac80e1b48948b401ae8c663f86d53e3e1b0db9078b1e3f8c773c3e`. Workflow run 47065378361 checked out that commit. A subsequent proof edit requires replacing the evidence head, blob, hash, size and workflow reference throughout the template. [Candidate source](https://github.com/tharunekam/math-work/blob/20d5767835e385ccebc3058a6dff796a5099135d/research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-a187142/proofs/oeis-a187142.R1.H1.lean) · [Checker run](https://github.com/tharunekam/math-work/actions/runs/47065378361)

## Complete the record

1. Read the raw unmodified checker verdict and run evidence. Confirm `evidence-head.txt`, `proof-sha256.txt`, `checker-head.txt` and the archived proof, exact `file` and target, check exit code, statement guard, axiom audit and `verdict = accepted`. Fill the kernel and official fields from the result. The previous run on digest `67601fbc…` rejected a different proof. Its pass review alone cannot bind the corrected digest.
2. Obtain the independent review of the final 64-digit digest and record that reviewer's ID. Commit the raw `verdict.json` and review to the live w01 run directory. At the resulting immutable evidence commit, confirm the exact proof still exists under that same run directory and has the accepted digest. The revision containing the receipt can be later than the workflow's checked source revision. Retain the checked source revision in both head fields. Set `kernel.report_ref`, `official_local.report_ref` and `official_local.verdict_ref` to the immutable GitHub blob URL of the raw verdict. Set `independent_review.report_ref` to the immutable review URL. The automated publisher parses the raw verdict URL and scans that specific revision for the source.
3. Refresh the current CONTROL branch head, blob, clock, and w01 plus exact-target lease tokens. Fill `now` with the UTC transaction time. Use the normal plan, verify, expected-head non-force CAS and readback for `record official_checked`. Check the canonical submission path `proofs/oeis-a187142.R1.H1.lean` in `artifact.path` and the separately identified nested archive path.
4. At `research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-a187142/publisher-ready.json` on the worker branch, commit the marker below after the official record. Read it back. Through another fresh CONTROL CAS, release the exact target with the publisher-handoff reason. An authorized direct-publication intent, an active lease or an existing upstream submission changes the action. The scheduled publisher consumes released, marked, officially checked work. [Operating protocol](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/docs/OPERATING_PROTOCOL.md#L35-L51) · [Coordinator schema](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/tools/COORDINATION.md#L44-L61) · [Publisher selection](https://github.com/tharunekam/math-work/blob/main/tools/oma_publish.py#L243-L301)

```json
{
  "path": "proofs/oeis-a187142.R1.H1.lean",
  "sha256": "9adf7b52faac80e1b48948b401ae8c663f86d53e3e1b0db9078b1e3f8c773c3e"
}
```

## Public tracking

| Observable | What it establishes |
|---|---|
| Immutable w01 verdict, exact-digest review, live marker and released `official_checked` CONTROL record | The worker offered an eligible handoff. |
| Submission-fork branch `oma/batch-fleet-<24 hex>` containing the canonical file and matching blob, with the verified base and head | A batch reached the fork. The branch key is computed from the upstream base and the entire selected path/digest map, so another proof in the same batch changes its name. |
| Upstream `[batch]` PR by `tharunekam` targeting `lefttosolve2/open-math-agents:main`, head on the identified submission fork, and canonical proof in its changed files | Submitted. Record the actual PR URL, branch, head, path and hash. The filing-order endpoint may also expose the PR. |
| Successful upstream CI on that exact batch head and a matching merged PR | Accepted, with intermediate-step scope. Match the per-file verdict, published proof bytes and merge commit. |

The macOS publisher records queue receipt, last run, retry state, and batch counts in its local state. The implementation publishes a fork ref and upstream PR as external effects. The public recovery reports are historical snapshots. A released marker alone cannot prove the scheduler has already polled it, and a math-work Actions run verifies the proof rather than scheduler uptake. A public downstream fork ref or PR is the first independently observable evidence after handoff. [Publisher implementation](https://github.com/tharunekam/math-work/blob/main/tools/oma_publish.py#L407-L431) · [External writes and checks](https://github.com/tharunekam/math-work/blob/main/tools/oma_publish.py#L485-L550) · [Status information](https://github.com/tharunekam/math-work/blob/main/FLEET_SETUP.md#automatic-publication)
