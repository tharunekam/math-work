# Continuing coordination and proof verification without a local shell

The fork has two existing push-triggered workflows. The hosted coordinator runs the original Python planner and returns a verifiable proposal through its job log. The w10 verifier runs the pinned Lean checker on a complete registered proof and returns a ZIP of evidence. Neither workflow changes CONTROL or grants ownership. [Coordinator operating guide](https://github.com/tharunekam/open-math-agents/blob/8093dc7c29d2c70629add501d4fe0e49954d12ed/research/math-fleet/hosted-coordinator/README.md) · [Verifier operating guide](https://github.com/tharunekam/open-math-agents/blob/1c3f550c92fd34bdf6c4905af48b330ff65f8fa2/research/math-fleet/verifier/README.md)

## 1. Request the original planner

Complete the ordinary admission checks. Prepare the original action with its real worker, run, worker generation, and applicable target generation, shard and evidence fields. Omit `now`. Submit `{"schema_version":1,"action":{...}}` by a single expected-head-protected commit changing only `research/math-fleet/hosted-coordinator/request.json` on `research/math-fleet-coordinator-host`. Preserve the captured base tree and set `force=false`. An independent caller can later change that file for another request. Each push run reads its own immutable event commit.

The workflow has only `contents: read`. It fetches exact CONTROL and its head, injects UTC, executes `plan` and `verify-proposal` against the same original snapshot, rechecks the head and emits ordered receipt frames. Authenticate the new push commit's tree and confirm the regular source entries below remain identical. All filenames under the hosted directory are relative to `research/math-fleet/hosted-coordinator/`. [Deployed workflow](https://github.com/tharunekam/open-math-agents/blob/8093dc7c29d2c70629add501d4fe0e49954d12ed/.github/workflows/math-fleet-coordinator-plan.yml) · [Reviewed finite-codec deployment](https://github.com/tharunekam/open-math-agents/blob/19d6bacd2b6ca423274c77737af4c8826b2d7e75/research/math-fleet/tools/HOSTED_COORDINATOR_FINITE_CODEC.md)

| Reviewed input | Git blob SHA-1 |
|---|---|
| `.github/workflows/math-fleet-coordinator-plan.yml` | `ca9052c67303cf0ca3f1c1e4ccb675646e4a3efc` |
| `plan.py` | `f6fb5e8bd97870bb1d41b7c90a10b9250ccebf56` |
| `test_plan.py` | `e6ec7a48d7c8b54efcd1cce8b490544d11addf34` |
| `read_receipt.js` | `982a64c88b322ff136d0a92283a995b1e8d6b52b` |
| `test_read_receipt.js` | `84de6f073b8e7d8cc6c723db24a7fae652bcb8c4` |
| Original `coordination.py` at `95e0cd5dde9320d65cb3f833b3f76531f3d1c4ff` | `065eb9ba371c29a2939d478e430c22b78ea36a1b` |
| `coordinator_worker_finite_floats.js` at `60b80d2d5e2b0633bd36aa12edbe4f50cd124772` | `1a8dcde361b644acee921aaf57a7452836305a1c` |

The reviewed workflow SHA-256 is `10678568f8297b7fb1e0c6a212296e7dc391b46a94caef50673462a13229060a`. The original Python SHA-256 is `d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0`. The repaired workflow first deployed at `deddbfab61227a2943487bcb6a3da6cae2f75499`. Its workflow and program blobs remained unchanged at the audited event.

## 2. Decode the authenticated job log

Use the GitHub connector's generic GET for `/repos/tharunekam/open-math-agents/actions/runs?event=push&head_sha=<request commit>&per_page=3`. Confirm the repository, exact event SHA, `push` event, host branch, coordinator workflow path, completed status and successful conclusion. Obtain its successful `plan` job from `github_fetch_workflow_run_jobs`. The dedicated commit-workflow wrapper filters for pull requests and misses these push runs. Read the exact request bytes and regular-file blob from the event tree. Capture the SHA-256 of the request bytes you actually sent independently of the receipt.

The following read-only JavaScript is for a code-mode environment exposing `tools`. Run the definition and call in the same JavaScript realm. Load the reviewed codec directly from the authenticated fixed Git blob. For a new request, re-establish its immutable commit-to-tree-to-regular-blob bindings first. A path read that times out or returns 429 has one documented fallback through the same repository's immutable tree and blob. The GitHub connector's generic blob GET returns exact decoded UTF-8 in `.structuredContent.content`; do not trim it, parse and reserialize it, or evaluate log or request text. [Trusted program-loading procedure](https://github.com/tharunekam/open-math-agents/blob/19d6bacd2b6ca423274c77737af4c8826b2d7e75/research/math-fleet/tools/COORDINATOR_WORKER.md) · [Immutable read procedure](https://github.com/tharunekam/open-math-agents/blob/19d6bacd2b6ca423274c77737af4c8826b2d7e75/research/math-fleet/tools/GITHUB_IMMUTABLE_READS.md)

```javascript
async function decodePlan({ eventSha, requestBlob, requestHash, jobId, historical = false }) {
  const repo = "tharunekam/open-math-agents";
  async function rawBlob(sha) {
    if (!/^[0-9a-f]{40}$/.test(sha)) throw Error("Invalid Git blob identity");
    const res = await tools.mcp__codex_apps__github_fetch({
      url: "https://api.github.com/repos/" + repo + "/git/blobs/" + sha
    });
    const value = res.structuredContent?.content;
    if (res.isError || typeof value !== "string") throw Error("Immutable blob read failed");
    return value;
  }
  const codecBlob = "1a8dcde361b644acee921aaf57a7452836305a1c";
  const readerBlob = "982a64c88b322ff136d0a92283a995b1e8d6b52b";
  const [codecText, readerText, requestText, log] = await Promise.all([
    rawBlob(codecBlob), rawBlob(readerBlob), rawBlob(requestBlob),
    tools.mcp__codex_apps__github_fetch_workflow_job_logs({ repo_full_name: repo, job_id: jobId })
  ]);
  if (log.isError || typeof log.structuredContent?.content !== "string") {
    throw Error("Authenticated job log unavailable");
  }
  // The fixed authenticated blob above is the reviewed codec's trust anchor.
  (0, eval)(codecText);
  const c = globalThis.MathFleetWorkerCoordinator;
  if (c.gitBlobSHA(codecText) !== codecBlob ||
      c.sha256(codecText) !== "1334b773fc69be7cfd9ac8fa644df7a36a5b90f7f307c4eaf4db4ad72af76358" ||
      c.gitBlobSHA(readerText) !== readerBlob ||
      c.sha256(readerText) !== "fe08e3eae5d537706e800170a18a8ebc7084ec6f6ed7b95624ec2e66c07b112d") {
    throw Error("Reviewed source identity mismatch");
  }
  if (c.gitBlobSHA(requestText) !== requestBlob || c.sha256(requestText) !== requestHash) {
    throw Error("Independent request identity mismatch");
  }
  (0, eval)(readerText);
  const options = { expected: { request: {
    commit: eventSha, blob_sha: requestBlob, sha256: requestHash, text: requestText
  } } };
  if (!historical) {
    const utc = (await tools.clock__curr_time({})).current_time;
    if (!/^\d{4}-\d\d-\d\d \d\d:\d\d:\d\d UTC$/.test(utc)) throw Error("Clock format");
    options.now = utc.replace(" ", "T").replace(" UTC", "Z");
  }
  return globalThis.MathFleetReceiptReader.decode(log.structuredContent.content, options, c);
}
```

For a recorded example call the function with event SHA `8093dc7c29d2c70629add501d4fe0e49954d12ed`, request blob `be1d8cb3fbb62c3b28cf1626c2f274245502cad4`, request SHA-256 `f398a07d12ad76a85417f5428061443c0d63a7ddaa0cb8a3be59f0b2507c2556`, job ID `143149842331` and `historical: true`. This reconstructs 1,857 frames, 742,578 bytes and SHA-256 `a9c9168613d07c2df01efc40691702de0d028cde7bc37b6ae317aeae91568919`. The action was `finish`, both Python commands exited zero, `valid_for_snapshot` was true, and `remote_write_performed` was false. The historical receipt has expired. Report only its digest and verdict fields when sharing a diagnostic. For adoption of a new receipt, keep `historical` false and require `freshness_verified === true`. [Audited run](https://github.com/tharunekam/open-math-agents/actions/runs/46790040733)

## 3. Apply an eligible proposal with compare-and-swap

1. If `receipt.proposal.result.changed` is false, leave CONTROL untouched. For a changed proposal, independently re-read the live control ref, its immutable commit and base tree, the regular `100644` entry at `research/math-fleet/CONTROL.json`, and its raw bytes. Compare the live head, blob, raw text, revision and state digest with `receipt.control` and `proposal.requires`. Recheck the original action's worker and target generations, ownership, admission, and real-time lease conditions for that operation.
2. Use `github_create_tree` with the captured base tree and a single `{path, mode:"100644", type:"blob", content:proposal.proposed_content}` entry. Verify the new file's blob equals `proposal.confirmation.control_blob_sha`. Create a commit with that tree and the captured control head as its sole parent. A staged tree or commit gives no ownership.
3. Immediately before the ref update, read current UTC again. Require `0 <= now - action.now <= 60 seconds`, valid live worker/target fences and the captured head. Use `github_update_ref` for `research/math-fleet-control`, the staged commit, `expected_sha` equal to the captured head, and `force:false`. Read back the resulting ref, regular file, exact proposed bytes, confirmation blob, revision, digest and action-specific ownership state before acting. If another transition has already advanced the head, inspect ancestry and the live ownership state before claiming any rights.

A stale or future-dated receipt, changed snapshot, expired fence or ref conflict requires a fresh plan against live state. A transport timeout during mutation leaves the result unknown until readback. A missing connector permission, rejected immutable read, or unavailable JavaScript evaluator is a concrete execution blocker. A completed CI plan alone does not authorize work. [Full protocol](https://github.com/tharunekam/open-math-agents/blob/19d6bacd2b6ca423274c77737af4c8826b2d7e75/research/math-fleet/docs/HOSTED_COORDINATOR_HANDOFF.md)

## 4. Run the pinned complete-proof checker

An owner with an independently reviewed, complete catalog candidate records its immutable source commit, path, Git blob and SHA-256. The live w10 owner checks existing evidence and in-flight requests, then pushes exactly one guarded request commit changing only `research/math-fleet/verifier/request.json` on `research/math-fleet/w10`. Use the fixed schema and `purpose:"proof_verification"`. The pin is the fork's checker `e191f84ed55c2358d609a1160837cbc1397e06bd`, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`. A new statement absent from that pinned checker requires the project's registration and checker-version procedures. [Fixed request fields](https://github.com/tharunekam/open-math-agents/blob/1c3f550c92fd34bdf6c4905af48b330ff65f8fa2/research/math-fleet/verifier/request.json) · [Read-only verification workflow](https://github.com/tharunekam/open-math-agents/blob/1c3f550c92fd34bdf6c4905af48b330ff65f8fa2/.github/workflows/math-fleet-verify.yml)

The runner uses read-only repository permission and serial verification. Match the actual push run and inspect `math-fleet-evidence-<event-sha>-<attempt>`. Check the ZIP digest, every `SHA256SUMS` member, exact proof and generated guard, environment, both exit codes, actual axiom report and official verdict. The historical 62,363-byte ZIP had 22 verified payload hashes and SHA-256 `5cda7c6ca8b81004fe872c1a8b3b795197bc90130fa7dd300a828809e6d80267`. Its `accepted` applied to that exact checked proof. Compiler execution occurs on the hosted runner. The ZIP contains evidence; the compiler cache stays in Actions. A connector can download the ZIP as a file reference. A worker unable to inspect ZIP members must pass it to the established verifier for that check before recording positive evidence. [Proof-evidence run](https://github.com/tharunekam/open-math-agents/actions/runs/46333145256)
