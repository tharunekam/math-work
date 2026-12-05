# W51 Rule 30 planner for connector-only sessions

This host produces original-planner claim, heartbeat and release proposals for `lefttosolve:Rule30.centerColumn_not_eventually_periodic`. Its repository token has content-read permission. The caller applies a selected proposal through the normal registry compare-and-swap. The [reviewed W10 implementation](https://github.com/tharunekam/math-work/commit/971fb0fbe43507b39684f9b63969ed6debc74230) supplies the runner and transport design.

## Install on the worker branch

On `tharunekam/math-work:research/math-fleet/w51`, install the workflow at `.github/workflows/w51-successor-proposal.yml` and install `driver.py`, `decode-log.js` and this file under `research/math-fleet/workers/w51/future-host/`. The workflow pins the driver by SHA-256. The original planner at `main:tools/agent_claims.py` must match Git blob `64238cfd456f6017c3e78dbf0747b44ac0cb435d` and SHA-256 `9afc5a4da293ce4d7ab1b859d05991da5ae164ac2262a898f2a2242767d0d03c`. It runs with an empty environment.

## Request a proposal

Commit JSON to `research/math-fleet/workers/w51/future-host/request.json` on W51. Changing this file triggers the host through a branch push. This path works for branch-only deployments. If the workflow is registered on the default branch, a manual dispatch on W51 accepts identical JSON as `request_json`.

Use the actual W51 run ID in the format `w51-rule30-YYYYMMDDtHHMMz` or `w51-rule30-YYYYMMDDtHHMMSSz`. Heartbeat and release require the active run and generation. Optional `checkpoint` identifies an existing immutable file under the worker directory. Omitting it preserves the current checkpoint. Increment `attempt` to retry under the same genuine session after a moved snapshot. The runner supplies the UTC action time. Replace placeholders and the sample generation below from the current session.

```json
{"op":"claim","run_id":"<actual W51 run ID>","attempt":1}
```

```json
{"op":"heartbeat","run_id":"<active W51 run ID>","generation":3,"attempt":1}
```

```json
{"op":"release","run_id":"<active W51 run ID>","generation":3,"checkpoint":{"commit":"<40-hex worker commit>","path":"research/math-fleet/workers/w51/STATE.json"},"attempt":1}
```

## Recover the original result in the connector

1. Record the request commit. Call `fetch_commit_workflow_runs` with `repo_full_name=tharunekam/math-work`, that `commit_sha` and `event=push`. Match the W51 workflow, branch and exact head. Fetch its jobs with `fetch_workflow_run_jobs` and match the successful `proposal` job of the expected attempt.
2. Call `fetch_workflow_job_logs` with the same repository and the numeric `job_id`. The full log is `result.structuredContent.content`. Keep it inside the execution context to preserve long frames.
3. Extract the runner's JSON receipt line and verify its task, run ID, operation and attempt. For `proposal_only`, read `decode-log.js` at the immutable deployment commit and validate the returned Git blob `23b993fd08bb8bc755b0cff25e55f2a27d89f29d`. Its SHA-256 is `088e306d391679f996ce7d6164825dc97cc4e631b94284268e50e86f2fa2eb5b`. The following code uses the verified decoder source and the retrieved log and receipt.

```javascript
const decode = Function(decoderSource + '\nreturn decodeW51SuccessorLog;')();
const recovered = decode(log);
if (recovered.sha256 !== receipt.proposal_sha256 ||
    recovered.proposal.new_blob !== receipt.new_blob ||
    recovered.proposal.task !== receipt.task ||
    recovered.proposal.run_id !== receipt.run_id ||
    recovered.proposal.generation !== receipt.generation ||
    recovered.proposal.status !== receipt.op) {
  throw Error('Proposal differs from its hosted receipt');
}
```

4. A `planner_no_change` receipt contains the original no-change result. A moved snapshot, mismatch, failed job or incomplete frame yields no replacement. Reconcile the live state before any retry. The run separately retains `receipt.json` and any `proposal.json` as an Actions artifact for two days.

## Apply and read back

Follow the [operations guide](https://github.com/tharunekam/math-work/blob/main/ORCHESTRATION.md). Fresh-read both control refs and their blobs. Match the modern head/blob against the proposal and the legacy head/blob against the receipt. Create one blob from the exact `recovered.proposal.content` string and verify its Git SHA equals `new_blob`. Change only `research/agent-operations/CONTROL.json` on the original modern tree, commit against the expected parent, and update `agent-operations` with `expected_sha=expected_head` and `force=false`.

Read back the committed control and exact task, owner, generation, expiry and checkpoint. Re-read the legacy registry for competing ownership, acceptance or publication intent. After a timeout, inspect the live ref and committed state before retrying. A moved head requires a new proposal. Public problem-desk assignment and release follow the fleet's separate desk procedure.

## Validation

The local preflight passed 66 cases. The independent snapshot replay recovered 120,033 bytes across 79 frames for an original historical W51 heartbeat and rejected four damaged frames. No replay was applied. `offline-preflight.json` and `snapshot-replay.json` record the tests. For reproduction, save the exact original planner and registry files at the immutable refs and filenames specified in `replay_snapshot.py`. Run `python test_driver.py <planner-file>` and `python replay_snapshot.py <snapshot-directory>`. Record the real hosted request commit, Actions run and job, receipt and readback when the caller invokes the host.
