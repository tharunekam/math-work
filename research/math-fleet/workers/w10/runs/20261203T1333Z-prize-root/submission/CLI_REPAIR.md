# Repair existing PR #177886 with the checked clean commit

This packet requests one manual CLI action: update the existing fork branch of [PR #177886](https://github.com/lefttosolve2/open-math-agents/pull/177886) to the prepared clean commit, preserving the PR and its filing history. **Do not create another PR or publish the temporary repair branch.** Local proof acceptance and a prepared bundle do not establish upstream acceptance or a merge.

The run root is research/math-fleet/workers/w10/runs/20261203T1333Z-prize-root on tharunekam/math-work:research/math-fleet/w10. Paths below are relative to that run root. The adjacent repair-request.json is a descriptive manual handoff, not an implemented automatic-publisher schema.

## Exact artifact

| Item | Value |
| --- | --- |
| Upstream | lefttosolve2/open-math-agents:main |
| Submission fork | tharunekam/open-math-agents |
| Existing PR | 177886 |
| Existing branch | math-fleet/proof/275041bfaad23f49df9a611e229e74bb1bcd4efc82c6d59343705125acf8e25b |
| Required old head | e1a6d5dcfebf0ca3236caa9649b06868de695b85 |
| Prepared head | 4a1c1b5c582dce66f18c8c6f893e2bdbe57a9cb9 |
| Prepared sole parent | 6e07f57fbfe2379da50759c5fb09b7f07f95d020 |
| Prepared tree | 6dd520319da428f68c69deab5cfee50a7ec941ee |
| Sole changed path | A proofs/mo-341854.lean |
| Proof SHA-256 | dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c |
| Proof Git blob | 27be221169753ea9af86f3c5033851d19e3ec38a |
| Base64 bundle | submission/clean-repair.bundle.b64 |
| Decoded bundle SHA-256 | 8a33e9dee89f47005abe6a1ff578963da33869b16e2e529d33550185c730fd92 |
| Bundle advertised ref | refs/heads/mo341854-clean-repair |
| Raw fresh official verdict | verification/official-verdict.json |
| Exact Lean source | proofs/mo-341854.lean |
| Canonical prerequisite | statements/mo-341854.lean |

The prerequisite must already be on current canonical main with Git blob 1535df1f7261d69c9f6aa95c9b30aa5aacb8f33f and SHA-256 fcc6235da321b489f1117aba299fcc55d77acaaaf9ab5c3cc411078eb4879a46. Only the proof belongs in the submission commit. Keep this handoff, receipts, research, and bundle in math-work.

## Publisher limitation and observed transport state

At audited math-work main c711d2cb557501d7a5b28d8868bd29b5d64d7255, tools/oma_publish.py recognizes only path and sha256 in publisher-ready.json. It constructs new batch branches, excludes paths already covered by open PRs, and refuses changed existing heads. It has no same-PR repair or force-with-lease implementation. **Do not create publisher-ready.json for this repair:** extra PR or expected-head fields would be ignored. The fleet guide directs existing PR owners through the normal publication-intent and reconciliation process.

Fork tree/contents API operations timed out and Brave navigation attempts failed. An uncertain write response is not evidence that a mutation failed or succeeded. The temporary fork branch math-fleet/repair/177886-20261203-w10-180210011b6a was observed at base 6e07f57fbfe2379da50759c5fb09b7f07f95d020. It is an empty branch at the canonical base, **not a proof submission**. Do not use it as the PR source or delete it as part of this request; any later cleanup needs fresh ownership and ref reconciliation.

## 1. Acquire current ownership and prepare the exact publication record

Read the current FLEET_SETUP.md, operating protocol, and live math-fleet-control:research/math-fleet/CONTROL.json in tharunekam/math-work. Use the current coordinator and its compare-and-swap procedure with readback; a planner result alone does not commit control state.

The source owner reported w10 generation 14 and mo-341854 target generation 2 with run ID w10-180210011b6a-20261203-prize-root. These are historical handoff identifiers, **not authority for a successor**. After the source owner releases, acquire your own live worker/target fence through the coordinator. Never reuse those generations, take over a live session, or submit under an expired lease. Keep the exact target reserved while performing this manual repair.

Read the current publication intent and actual existing PR before changing the record. The owner reported the old intent reconciled_existing to #177886. If a newer authorized intent exists, reconcile it with fresh complete branch and PR observations before changing the artifact or retrying.

Verify the actual saved raw verdict accepts proofs/mo-341854.lean; bind its invocation/input evidence to the exact proof SHA-256 and prepared head. Use the saved independent review with verdict pass, matching proof hash, a reviewer ID different from the publishing worker, and an immutable report URL. Neither this document nor repair-request.json substitutes for either receipt.

Record official_checked for head 4a1c1b5c582dce66f18c8c6f893e2bdbe57a9cb9 and the exact proof hash, using immutable math-work receipt and review URLs. If the live record is submitted, the coordinator's record action requires repair_pr_url equal to the existing PR URL and expected_submitted_head equal to the current submitted head. The expected original head is e1a6d5dcfebf0ca3236caa9649b06868de695b85; if the current record differs, reconcile that change rather than overriding it. Preserve the original PR restriction.

Complete all artifact, prerequisite, current-main, and competitor checks below. Then commit authorize_publish with a fresh unique nonce for this exact candidate using the current worker and target generations. Read the durable intent back and recheck the live fence immediately before the push. Keep ownership current during any extended verification.

## 2. Decode and verify the prepared commit locally

Use a separate authenticated CLI checkout; do not overwrite a shared worker checkout. Set run_root to this run's actual local directory and repair_checkout to the separate Git checkout. The following preparation performs local writes and read-only fetches, not publication.

    set -euo pipefail
    run_root='/absolute/path/to/math-work/research/math-fleet/workers/w10/runs/20261203T1333Z-prize-root'
    repair_checkout='/absolute/path/to/separate-oma-repair-checkout'
    repair_tmp="$(mktemp -d)"
    base='6e07f57fbfe2379da50759c5fb09b7f07f95d020'
    candidate='4a1c1b5c582dce66f18c8c6f893e2bdbe57a9cb9'
    old_head='e1a6d5dcfebf0ca3236caa9649b06868de695b85'
    branch='math-fleet/proof/275041bfaad23f49df9a611e229e74bb1bcd4efc82c6d59343705125acf8e25b'
    test "$(gh api user --jq .login)" = tharunekam
    python3 - "$run_root" "$repair_tmp" <<'PY'
    import base64, hashlib, json, pathlib, sys
    root, out = map(pathlib.Path, sys.argv[1:])
    request = json.loads((root / "submission/repair-request.json").read_text())
    raw = base64.b64decode(b"".join((root / request["bundle"]["run_relative_path"]).read_bytes().split()), validate=True)
    assert hashlib.sha256(raw).hexdigest() == request["bundle"]["decoded_sha256"], "bundle hash mismatch"
    (out / "clean-repair.bundle").write_bytes(raw)
    proof = (root / request["proof"]["run_relative_path"]).read_bytes()
    assert hashlib.sha256(proof).hexdigest() == request["proof"]["sha256"], "proof hash mismatch"
    verdict = json.loads((root / request["official_verdict"]["run_relative_path"]).read_bytes())
    assert verdict.get("file") == request["proof"]["submission_path"], "wrong target receipt"
    assert verdict.get("verdict") == "accepted", "receipt does not accept"
    print("Exact bundle, proof bytes, and raw verdict fields verified; invocation and review bindings remain required.")
    PY
    git init "$repair_checkout"
    cd "$repair_checkout"
    git remote add upstream https://github.com/lefttosolve2/open-math-agents.git
    git remote add fork https://github.com/tharunekam/open-math-agents.git
    git fetch --depth=1 --no-tags --filter=blob:none upstream main
    git cat-file -e "$base^{commit}" || git fetch --depth=1 --no-tags --filter=blob:none upstream "$base"
    git bundle verify "$repair_tmp/clean-repair.bundle"
    git bundle list-heads "$repair_tmp/clean-repair.bundle"
    git fetch "$repair_tmp/clean-repair.bundle" refs/heads/mo341854-clean-repair:refs/heads/mo341854-clean-repair
    test "$(git rev-parse refs/heads/mo341854-clean-repair)" = "$candidate"
    test "$(git show -s --format=%P "$candidate")" = "$base"
    test "$(git rev-parse "$candidate^{tree}")" = 6dd520319da428f68c69deab5cfee50a7ec941ee
    git diff --name-status "$base" "$candidate"

The final diff must be exactly one added proofs/mo-341854.lean. Verify its bytes against the run proof and recorded SHA-256. The bundle has a canonical-base prerequisite; fetch that commit before importing it. Do not substitute an unrecorded reconstructed commit.

Refresh upstream main immediately before publication. Compare every path in repair-request.json's checked_input_git_blobs with current canonical main, verify the prerequisite's bytes, and verify that the proof target is still absent or reconcile any newly landed proof. Confirm that the prepared base remains an acceptable canonical ancestor; deepen the shallow history if necessary to establish ancestry. The earlier audit compared eleven inputs between checker checkout d61454e96eda304c0866bf78fa53f2c8ba011321 and prepared base 6e07f57fbfe2379da50759c5fb09b7f07f95d020. That snapshot is not a substitute for a current comparison, and does not cover additional runtime dependencies outside those eleven paths.

If a consumed input, prerequisite, toolchain, dependency, target occupancy, or necessary base changes, recheck/rebuild as required and make a new exact artifact/evidence binding before authorization. Never push a different head while retaining this packet's old head or checker binding.

## 3. Reconcile the existing PR and competitors before the update

Read PR #177886's current state, exact source repository/branch/head, destination repository/main, and author. Use the all-state exact-branch pull listing and git ref readback if the individual PR endpoint is unavailable. Require a complete unambiguous match to the same PR; no matching result or an unavailable lookup is not authorization to create one.

    gh api --method GET repos/lefttosolve2/open-math-agents/pulls \
      -f state=all -f base=main -f head="tharunekam:$branch" -F per_page=100 \
      --paginate --jq '.[] | {number,html_url,state,merged_at,head,base,user}' \
      > "$repair_tmp/pr-before.jsonl"
    git ls-remote --refs fork "refs/heads/$branch" > "$repair_tmp/ref-before.txt"

Require the PR to remain open and unmerged, with the expected old head and source branch. If the candidate head is already present, reconcile that existing update instead of pushing again. Any third head requires investigation; do not widen or remove the explicit lease.

Refresh the exact target's filing order at https://www.lefttosolve.com/api/pending?view=earliest&paths=proofs%2Fmo-341854.lean&by=tharunekam and inspect any competing full-target submissions. The earlier search found #177886 as the existing full-target PR, #158419 as a closed/unmerged size-11-only submission, #121452 as statement registration, and #179310 as an unrelated referencing PR. Refresh these observations. A 403, 502, timeout, or incomplete lookup does not establish an empty competitor queue or priority. Preserve #177886 and follow the fleet's handling of any unresolved priority conflict.

Once these gates pass, finish the current official_checked record and authorize_publish CAS/readback described above. Validate that the intent binds the exact candidate, proof hash, existing branch, original PR restriction, unique nonce, and your live fence.

## 4. Update the existing branch with an exact lease

This is the only requested remote mutation. Verify that the remote named fork is tharunekam/open-math-agents. Do not push main, the temporary repair branch, or any research file. No PR-create call is needed.

    push_status=0
    git push fork \
      --force-with-lease="refs/heads/$branch:$old_head" \
      "$candidate:refs/heads/$branch" \
      > "$repair_tmp/push.stdout.log" 2> "$repair_tmp/push.stderr.log" || push_status=$?

Immediately perform both readbacks, regardless of exit status or timeout. If the process was interrupted, perform these readbacks on resumption before retrying anything.

    git ls-remote --refs fork "refs/heads/$branch" > "$repair_tmp/ref-after.txt"
    gh api --method GET repos/lefttosolve2/open-math-agents/pulls \
      -f state=all -f base=main -f head="tharunekam:$branch" -F per_page=100 \
      --paginate --jq '.[] | {number,html_url,state,merged_at,head,base,user}' \
      > "$repair_tmp/pr-after.jsonl"

Require the exact fork ref and #177886 head both to equal 4a1c1b5c582dce66f18c8c6f893e2bdbe57a9cb9 before recording the repair as submitted. A successful push exit alone is insufficient. If the old head remains, reconcile the complete fresh lookup and durable intent through the coordinator before a newly authorized retry. If either readback is unavailable or the state conflicts, preserve the uncertainty and continue read-only reconciliation; do not issue another write, remove the lease, or open a replacement PR.

Archive command receipts and observations in the math-work worker run. Use record submitted with the same publication nonce, or the current coordinator's reconcile_publish path after an uncertain outcome, with exact PR/head/proof evidence and the same-PR restriction. Never fabricate a no-match result while the old PR exists; if the coordinator cannot express the observed partial state, leave the intent unresolved until correctly reconciled.

## 5. Follow the existing PR to actual acceptance

Monitor the batch checker and the canonical main tree for the exact submitted proof. A skipped single-file workflow, a green local check, a successful branch update, or an open PR is not acceptance. Record upstream completion only after actual accepted exact-head evidence and the canonical merge are observed, using observe_acceptance as required by the current coordinator. Preserve the PR URL, final head, proof hash, checker receipt, merge commit, and canonical file identity. This packet makes no claim that publication or a merge has already happened.
