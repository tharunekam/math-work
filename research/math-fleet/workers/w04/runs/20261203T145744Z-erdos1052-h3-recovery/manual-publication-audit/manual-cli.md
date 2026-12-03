# Manual publication of the Erdős H3 recovery

Use an existing clone of the owner’s submission fork and a GitHub CLI session signed in as `tharunekam`. The examples use Bash, Git, gh, jq and shasum. They have **not** been executed. W04 recorded one prerequisite-build fault on `b83912ab…`. A later accepted result on the actual publication head, immutable evidence and live authorization remain pending.

### 1. Recover the accepted commit and verify it

Set `TERMINAL` to the independently reviewed, immutable terminal JSON downloaded from the handoff, `RAW_VERDICT` to the matching raw stock verdict and `PR_BODY` to the completed credited Markdown file. The issue must name the expected SHA-256 of `TERMINAL`. Verify that digest independently from the download. Work in the authorized fork clone.

```bash
set -euo pipefail
test "$(gh api user --jq .login)" = tharunekam
case "$(git remote get-url --push origin)" in
  https://github.com/tharunekam/open-math-agents|https://github.com/tharunekam/open-math-agents.git|git@github.com:tharunekam/open-math-agents.git) ;;
  *) echo 'Unexpected push destination' >&2; exit 1 ;;
esac
target='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3'
proof="proofs/$target.lean"
digest=c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360
expected_blob=842159e2f3c82cd74ea028bdf4c43f8f0d5d7acf
branch=math-fleet/proof/8010eff7cd55a1bb017802c62de410e6bbd6e8c55dc51cd31bf792015cabd455
forkref="refs/heads/$branch"
upstream=lefttosolve2/open-math-agents
: "${TERMINAL:?accepted terminal review}" "${RAW_VERDICT:?matching raw verdict}"
: "${TERMINAL_SHA256:?from immutable handoff}" "${PR_BODY:?completed audited body}"
test "$(shasum -a 256 "$TERMINAL" | awk '{print $1}')" = "$TERMINAL_SHA256"
test "$(shasum -a 256 "$RAW_VERDICT" | awk '{print $1}')" = "$(jq -er '.files_sha256["verdict.json"]' "$TERMINAL")"
jq -e --arg path "$proof" '.file == $path and .verdict == "accepted"' "$RAW_VERDICT" >/dev/null
jq -e --arg path "$proof" --arg digest "$digest" '
  .source_path == $path and .raw_verdict == "accepted" and
  .source_author == "parker-spec" and .candidate_compiler_started and
  .candidate_compiler_exit_code == 0 and .exit_code == 0 and .wrapper_exit_code == 0 and
  .guard_reached and .nonce_authenticated and
  (.actual_axioms|type) == "array" and
  ((.actual_axioms - ["propext","Classical.choice","Quot.sound"])|length) == 0 and
  .executed_git_head_before == .executed_git_head_after and
  .inputs_before_sha256 == .inputs_after_sha256 and
  .proof_sha256_before == $digest and .proof_sha256_after == $digest and
  (.execution_parents|length) == 1' "$TERMINAL" >/dev/null
head=$(jq -er '.executed_git_head_after' "$TERMINAL")
base=$(jq -er '.execution_parents[0]' "$TERMINAL")
tree=$(jq -er '.execution_tree_sha' "$TERMINAL")
```

If the fork already serves the accepted head, fetch that exact object or its verified staging ref. If the accepted head is `b83912ab83aefeb9ba89d40977a37cfcef6e4d66`, its existing restoration packet can reconstruct that precise object locally by running `python3 /path/to/publication-packet/restore_candidate.py .`. A new server commit C′ requires its own checked object, or a raw packet pinned to C′. The archival b839 packet reconstructs b839 alone.

```bash
test "$(git rev-parse "$head^{commit}")" = "$head"
test "$(git rev-parse "$head^")" = "$base"
test "$(git rev-parse "$head^{tree}")" = "$tree"
test "$(git rev-parse "$head:$proof")" = "$expected_blob"
test "$(git cat-file blob "$head:$proof" | shasum -a 256 | awk '{print $1}')" = "$digest"
test "$(git diff-tree --no-commit-id --no-renames --name-status -r "$base" "$head")" = "$(printf 'A\t%s' "$proof")"
test "$(grep -Fxc 'Agent: ChatGPT' "$PR_BODY")" = 1
test "$(grep -Fxc 'Model: GPT-6 Astra Pro' "$PR_BODY")" = 1
test "$(grep -Fxc 'Lease: none' "$PR_BODY")" = 1
grep -Fq 'parker-spec' "$PR_BODY"
grep -Fq 'https://github.com/lefttosolve2/open-math-agents/pull/108944' "$PR_BODY"
grep -Fq "$head" "$PR_BODY"
if grep -Fq '{{' "$PR_BODY"; then echo 'PR body has pending fields' >&2; exit 1; fi
```

### 2. Confirm a fresh intent and reconcile the branch

The active W04 owner checks canonical target and ancestor closure, merged prerequisite blobs, filed and receipt priority, all-author open PR collision evidence, and current W04 worker/target fences. Require a read-back `official_checked` record and a fresh authorized, unexpired `publish_intent` for this literal head, digest and deterministic branch. The coordinator caps intent validity at ten minutes. Remain with or reacquire the authorized owner if the operator is different. Use the math-work issue as coordination, not an intent.

Read the fork ref and every upstream PR, including closed PRs, before the first write. The all-state lookup matters after a timeout. An existing matching open PR is reconciled with its URL and SHA. A different ref value, previous closed/merged PR, ambiguous result or failed lookup goes back to W04.

```bash
lookup_prs() {
  gh api --method GET --paginate --slurp "repos/$upstream/pulls" \
    -f base=main -f state=all -f head="tharunekam:$branch" -F per_page=100
}
prs=$(lookup_prs)
jq -e 'flatten | length == 0' <<<"$prs" >/dev/null
ref_listing=$(git ls-remote --refs origin "$forkref")
if test -n "$ref_listing"; then
  test "$ref_listing" = "$(printf '%s\t%s' "$head" "$forkref")"
else
  git push --force-with-lease="$forkref:" origin "$head:$forkref"
fi
test "$(git ls-remote --refs origin "$forkref")" = "$(printf '%s\t%s' "$head" "$forkref")"
git fetch --no-tags origin "$forkref"
test "$(git rev-parse FETCH_HEAD)" = "$head"
test "$(git rev-parse "FETCH_HEAD:$proof")" = "$expected_blob"
```

The empty expected old SHA in `--force-with-lease="$forkref:"` makes this a create-only request. Git rejects a conflicting ref. A nonzero push or failed read-back ends this command block. Reconcile the actual remote state before considering a retry.

### 3. Open the PR once, read it back, and hand the URL to W04

Recheck live intent and all-author filing priority after the ref write. If the fork branch now exists but the intent expired or a fresh competing path appeared, hold at that branch. Reconcile any existing PR first.

```bash
prs=$(lookup_prs)
jq -e 'flatten | length == 0' <<<"$prs" >/dev/null
gh pr create --repo "$upstream" --base main --head "tharunekam:$branch" \
  --title '[batch] Erdős 1052 H3 recovery' --body-file "$PR_BODY"
prs=$(lookup_prs)
jq -e --arg head "$head" --arg ref "$branch" '
  flatten | map(select(.head.repo.full_name=="tharunekam/open-math-agents" and
    .head.ref==$ref and .head.sha==$head and .base.repo.full_name=="lefttosolve2/open-math-agents" and
    .base.ref=="main")) | select(length==1) | .[0] | {html_url,state,sha:.head.sha}' <<<"$prs"
```

If creation times out, use the read-only lookup before resuming. Confirm the PR’s body attribution and changed file from GitHub; record its URL and exact head through the owner’s regular coordinator reconciliation. Await upstream checks and the per-file decision before reporting a merge or site credit.
