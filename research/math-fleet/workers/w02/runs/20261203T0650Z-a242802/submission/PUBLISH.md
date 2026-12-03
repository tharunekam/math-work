# Publish the finite A242802 proof

Worker `w02` verified `oeis-a242802.R1.H1` for every integer from 4 through 3,000 inclusive. The unmodified local checker accepted the proof. The infinite tail H2 remains open. At handoff, writes to the submission fork through the connector timed out and the fork page returned HTTP 504. The candidate is preserved in the bundle and in the fleet handoff. Obtain current remote state before recording a PR or merge.

## Restore and verify the candidate

Use Bash from the directory containing this guide and the downloaded bundle. Set `check_repo` to an existing Git checkout of Open Math Agents. These commands use URLs directly and preserve its active checkout. A base-only bundle needs its recorded parent in the receiving repository.

```bash
set -euo pipefail
packet_dir=$(pwd -P)
check_repo=/absolute/path/to/open-math-agents
target=oeis-a242802.R1.H1
file="proofs/$target.lean"
up=lefttosolve2/open-math-agents
owner=tharunekam
fork=tharunekam/open-math-agents
up_url="https://github.com/$up.git"
fork_url="https://github.com/$fork.git"
target_hash=e0a038d5fdb1f3bf6a07476c25faf8f0df0e4960b3b24199658cf015e1696ab7
branch="math-fleet/proof/$target_hash"
parent=007c0c6f58b7dec5780920e44b0859e555e7fb6a
candidate=ab8eed62b1641bd1432b6704478f97f781180d4c
tree=845085775cb6ee004084c9bbf16e2eca4d4abe53
blob=2e414d01cccca823f1b7050ddef8a2af96ac54e8
proof_digest=7548cf6ea5f983b6154acf829d25ef65a119013db413dd966ccaa5bd5372c8a4
bundle="$packet_dir/$target.bundle"
test "$(gh api user --jq .login)" = "$owner"

printf '%s  %s\n' 95331829c5c7b45cbb5b7dd7176ab0a2a1fea4ba908c503916b4592d56f02eee "$bundle" | sha256sum -c -
git -C "$check_repo" cat-file -e "$parent^{commit}" 2>/dev/null ||
  git -C "$check_repo" fetch --no-tags --depth=1 --filter=blob:none "$up_url" "$parent"
git -C "$check_repo" bundle verify "$bundle"
git -C "$check_repo" fetch --no-tags "$bundle" "refs/heads/$branch"
test "$(git -C "$check_repo" rev-parse FETCH_HEAD)" = "$candidate"
test "$(git -C "$check_repo" rev-parse "$candidate^")" = "$parent"
test "$(git -C "$check_repo" rev-parse "$candidate^{tree}")" = "$tree"
test "$(git -C "$check_repo" rev-parse "$candidate:$file")" = "$blob"
test "$(git -C "$check_repo" diff --name-status "$parent" "$candidate" --)" = "$(printf 'A\t%s' "$file")"
test "$(git -C "$check_repo" cat-file -s "$blob")" = 30701
test "$(git -C "$check_repo" show "$candidate:$file" | sha256sum | cut -d' ' -f1)" = "$proof_digest"
```

The exact parent tree is `10da3a4c7c894aa5e57ec293367c0af7af0194e4`. The alternative patch has SHA-256 `6672f841cb3658b6e4464fcdda117ea2b410acfcdbff7b0d1ddc7ed938149e92`. Applying the patch may create a different commit. Restore the bundle to reproduce the published candidate identity. The binding, tool pins, and original verdict are in the verification packet. The verdict SHA-256 is `df083bc3219005f81c82973601cd9850d6a233583eb655e2ee679a8701fa55bb`. [Binding](../official/candidate-head-binding.json) · [Verdict](../official/verdict.json) · [Checker command and inputs](../official/command-receipt.json)

## Refresh availability and ownership

1. Fetch upstream main once, store its exact head, and inspect the target. If the proof is already merged, reconcile ownership, actual PR, and checked bytes. If the desk shows the target closed through a reduction, skip a new PR. Confirm this exact H1 and its original statement are present.
2. Query the earliest-pending index for the exact proof path, the fork's exact branch, and upstream PRs for that branch. Also search open upstream PR titles for the exact ID. Inspect changed files for plausible matches, including indexed batch PRs with unrelated titles. For each match verify base `main`, state, owner, head, and exact added/modified path. Reuse an existing matching PR from this account. If another author has an earlier exact proof, defer publication.
3. The authoritative registry is `tharunekam/math-work:math-fleet-control`, file `research/math-fleet/CONTROL.json`. Read its current head and blob together. Resume the live owner or acquire the `w02` lane and exact target through the current planner. Respect the site's current claim/heartbeat instructions and handle any STOP. Historical run IDs, generations, and service lease secrets are unsuitable for a new publication.
4. Commit planner transitions with the registry's branch-head compare-and-swap and verify the new branch head, control blob, worker and target generations. Reconcile any previous unresolved publication with `reconcile_publish` before retrying. Supply a fresh complete lookup of the canonical branch and matching PRs, with sources and time. A timeout or HTTP 504 leaves the remote result unknown.
5. Read back the exact artifact at `official_checked` for this worker, path, hash and candidate head. If needed, record its kernel evidence, independent review and official verdict from this packet. [Fleet coordinator protocol](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/tools/COORDINATION.md) · [Upstream submission instructions](https://lefttosolve.com/join.txt)

```bash
git -C "$check_repo" fetch --no-tags --depth=1 --filter=blob:none "$up_url" refs/heads/main
up_now=$(git -C "$check_repo" rev-parse FETCH_HEAD)
git -C "$check_repo" ls-tree "$up_now" -- "$file" statements/oeis-a242802.lean reductions/oeis-a242802.R1.lean
curl -fsSG https://lefttosolve.com/api/pending --data-urlencode view=earliest --data-urlencode "paths=$file"
curl -fsS "https://lefttosolve.com/api/problems/$target"
git ls-remote --heads "$fork_url" "refs/heads/$branch"
gh api --method GET "repos/$up/pulls" -f state=all -f base=main -f "head=$owner:$branch" --paginate \
  --jq '.[] | {number,state,merged_at,head:.head.sha,url:.html_url}'
gh api --method GET search/issues -f "q=repo:$up is:pr is:open base:main in:title \"$target\"" \
  -F advanced_search=true -F per_page=20 --jq '{total_count,incomplete_results,items:[.items[]|{number,title,html_url}]}'
```

For a possible matching PR, run `gh pr view NUMBER --repo "$up" --json state,baseRefName,headRefOid,changedFiles,files,url`. If the returned paths are incomplete, use `gh api --paginate "repos/$up/pulls/NUMBER/files" --jq '.[]|{filename,status}'`. Treat failed, stale, truncated or incomplete lookups as inconclusive. For an unresolved intent, reconcile against all potentially matching open batches and the canonical fork ref before writing.

Compare the current upstream sources against the checksummed inputs in the command receipt. An unrelated upstream commit alone does not invalidate the mathematical check. Rerun the unmodified official checker under the shared runtime's exclusive lock if the proof bytes, statement, reduction, checker, catalogs used by lint, or Lean dependency pins change. Recheck the independent guards for changed proof/statement inputs and record the resulting exact hashes. Follow the fleet's current-main rule when constructing a fresh PR. If upstream has advanced from the recorded parent, prepare a successor candidate on the newly fetched base using the checked blob. A temporary Git index keeps the current checkout intact. Verify the displayed diff again. Record the new head/tree and proof digest in a fresh binding and refresh the registry's official evidence for that head. Reconcile a previous unresolved intent before changing the recorded artifact. An existing matching PR follows the same-PR repair procedure. [Fleet publishing guide](https://github.com/tharunekam/math-work/blob/main/FLEET_SETUP.md)

```bash
if test "$up_now" != "$parent"; then
  tmp_index_dir=$(mktemp -d)
  GIT_INDEX_FILE="$tmp_index_dir/index" git -C "$check_repo" read-tree "$up_now"
  GIT_INDEX_FILE="$tmp_index_dir/index" git -C "$check_repo" update-index --add --cacheinfo "100644,$blob,$file"
  tree=$(GIT_INDEX_FILE="$tmp_index_dir/index" git -C "$check_repo" write-tree --missing-ok)
  candidate=$(git -C "$check_repo" -c user.name=Tharun \
    -c user.email=87104995+tharunekam@users.noreply.github.com \
    commit-tree "$tree" -p "$up_now" -m "Prove the finite range of $target")
  parent=$up_now
  test "$(git -C "$check_repo" diff --name-status "$parent" "$candidate" --)" = "$(printf 'A\t%s' "$file")"
  test "$(git -C "$check_repo" rev-parse "$candidate:$file")" = "$blob"
  printf 'Successor head %s on %s with tree %s\n' "$candidate" "$parent" "$tree"
fi
```

## Push and open one batch PR

After complete reconciliation, create an `authorize_publish` intent for the selected exact head with a unique nonce. Commit it to the registry and read it back. The intent lasts up to ten minutes. Verify the expiry, both generations and the current fork/PR state immediately before each external write. A fork ref already pointing to the expected commit is ready for the PR lookup. A different remote head needs investigation. Retain an existing own PR and its branch when doing a repair. Keep research records on `math-work`.

```bash
remote_line=$(git ls-remote --heads "$fork_url" "refs/heads/$branch")
if test -z "$remote_line"; then
  git -C "$check_repo" push "$fork_url" "$candidate:refs/heads/$branch"
else
  test "$remote_line" = "$(printf '%s\trefs/heads/%s' "$candidate" "$branch")"
fi
test "$(git ls-remote --heads "$fork_url" "refs/heads/$branch")" = "$(printf '%s\trefs/heads/%s' "$candidate" "$branch")"
```

The archived PR body lists the exact file with `none` in the lease column. The current client uses this value when the publisher has no recorded site lease for the target. At publication, use the authorized route and the publisher's current lease state. If the publisher holds a current desk lease, let the normal reference client insert that lease into its per-file row, or put the current lease in the row of a private, temporary PR body. Keep the version archived in `math-work` free of service lease tokens. A historical or released lease cannot stand in for a current lease. Use the resulting body path as `pr_body` below. [Reference batch client](https://github.com/lefttosolve2/open-math-agents/blob/007c0c6f58b7dec5780920e44b0859e555e7fb6a/tools/oma.sh#L665)

Repeat the exact PR lookup and fence check. When the branch is verified and no matching PR exists, run the following command once. If GitHub times out, recover the actual outcome through the reconciler before attempting another write.

```bash
pr_body=${pr_body:-"$packet_dir/PR_BODY.md"}
pr_url=$(gh pr create --repo "$up" --base main --head "$owner:$branch" \
  --title '[batch] Prove oeis-a242802.R1.H1 for 4 through 3000' \
  --body-file "$pr_body")
gh pr view "$pr_url" --repo "$up" --json url,state,baseRefName,headRefOid,headRefName,changedFiles,files
```

Verify the returned URL belongs to upstream, `headRefOid` equals the authorized commit, the base is `main`, and the PR contains the single exact proof path. Record `submitted` with the URL, head, path, SHA-256 and the same publish nonce, then read the transition back. Follow the desk's release procedure for a submitted target and keep the internal registry consistent with its current lease state.

## Record the actual upstream outcome

Read the official batch check and per-file verdict for the exact PR head. Record a rejection or pending outcome as observed. After GitHub reports a merge, obtain the actual merge commit and check the proof blob and SHA-256 on upstream. The batch workflow can land files individually, so require an accepted verdict for this file and its presence in the merged tree. Apply `observe_acceptance` with the successful official check URL for the exact head and matching merge evidence. Credit applies to finite H1. The parent conjecture also requires the H2 tail.
