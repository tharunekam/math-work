# Archived 19-file candidate

The current publisher is pursuing the dedicated one-proof branch `oma/batch-a354457`. **Leave the 19-file branch and PR untouched during that attempt.** Once A354457 has its own canonical PR or has landed, exclude its path from any further batch. Removing a path changes the candidate commit and requires a new diff, check, and receipt. The remaining 18 proofs also need fresh reconciliation. This packet preserves exactly the earlier 19-file candidate.

The Git bundle exports `3152506c920db7440af5914a2b169a746038f71b`, tree `b26035ba9917256a1dc91c5d91ec3a06de7102f6`. It contains the commit and changes to the two Git trees. All proof blobs are already in its first parent. The ordered parents are the previously published 21-file fork head `b20ac3b8c337f53a464f53d3f47913d388bc8078` and canonical base `fb72162b93fbe7a50ddbea840625c4cba123f4e7`.

## Import and verify locally

Run in Bash from the packet directory with Git and Python 3.9 or newer. The resulting bare repository has no checked-out worktree. The SHA-256 of the binary bundle is `864ccec1fe4cba8470ae195004c30e0e1d3dec028abf59a4b0b52a0d7e1f2d94` (1,575 bytes). If transported as text, decode `a354457-19.bundle.b64` using standard RFC 4648 base64 and compare the binary digest before use. The unwrapped text is 2,100 bytes with SHA-256 `77d9fab7a0a353c77d22d5b4e150fcb2043ce975e84bde88111b69a43a6ce4e1`.

```bash
set -euo pipefail
packet=$(pwd -P)
repo=$(mktemp -d)/publisher.git
old=b20ac3b8c337f53a464f53d3f47913d388bc8078
base=fb72162b93fbe7a50ddbea840625c4cba123f4e7
candidate=3152506c920db7440af5914a2b169a746038f71b
branch=oma/batch-20261202-231215-13p
target_ref=refs/heads/$branch
git init --bare --template= "$repo"
git -C "$repo" remote add origin https://github.com/tharunekam/open-math-agents.git
git -C "$repo" remote add upstream https://github.com/lefttosolve2/open-math-agents.git
git -C "$repo" fetch --no-tags --depth=1 --filter=blob:none origin "$old:refs/parents/old-fork"
git -C "$repo" fetch --no-tags --depth=1 --filter=blob:none upstream "$base:refs/parents/base"
python3 "$packet/verify_bundle.py" "$repo"
git -C "$repo" update-ref refs/heads/imported-a354457-batch "$candidate"
```

The verifier checks both file digests, the bundle prerequisites, the ordered parents, the root tree, all 19 regular proof files and their exact sizes, Git blobs and SHA-256 digests. It checks that all other Git entries match the recorded canonical base. Its result concerns Git source integrity. A candidate-head Lean verdict comes from the separately recorded unmodified checker run.

## Publisher procedure if the 19-file route is reselected

A single authenticated publisher must take ownership of this batch before any write. Reconcile the dedicated A354457 branch and PR first. Check canonical main, each exact proof and prerequisite, the per-path earliest pending index, all overlapping PRs and the exact-head official checker receipt. A competing or merged target means the archived commit must be revised first. Fill the two placeholders in the 19-file PR description using actual head and receipt evidence. Preserve the required `Agent:` and `Model:` lines. Use the named existing fork branch.

Read the current fork ref and both all-state PR listings. Stop on an API error, a collision, or a result whose status or head needs investigation. An empty response must be a successful JSON array. The absence of a particular branch-head PR alone does not establish availability of its 19 paths.

```bash
test "$(gh api user --jq .login)" = tharunekam
fork_head() {
  git -C "$repo" ls-remote --exit-code --heads origin "$target_ref" | cut -f1
}
branch_prs() {
  gh api --paginate --slurp --method GET repos/lefttosolve2/open-math-agents/pulls \
    -f state=all -f "head=tharunekam:$1" -f per_page=100 \
    --jq '[.[][] | {number,html_url,state,merged_at,head:.head.sha,base:.base.ref}]'
}
fork_head
branch_prs oma/batch-a354457
branch_prs "$branch"
```

For a newly authorized publication of these exact 19 paths, use a normal fast-forward from `old` to `candidate`. If the remote already has `candidate`, skip the push and reconcile the canonical PR. Any other remote head requires a fresh assessment. In this disposable bare repository a temporary pre-push hook checks the old SHA actually negotiated with Git. The server independently guards against a later ref race. Neither the fork nor any existing checkout receives a hook or configuration change.

```bash
test "$(fork_head)" = "$old"
git -C "$repo" merge-base --is-ancestor "$old" "$candidate"
mkdir -p "$repo/hooks"
cat > "$repo/hooks/pre-push" <<'HOOK'
#!/bin/sh
set -eu
IFS=' ' read -r local_ref new_sha remote_ref old_sha || exit 1
test "$local_ref" = refs/heads/imported-a354457-batch
test "$new_sha" = "$A354_EXPECTED_NEW"
test "$remote_ref" = "$A354_EXPECTED_REF"
test "$old_sha" = "$A354_EXPECTED_OLD"
if IFS= read -r additional_update; then exit 1; fi
HOOK
chmod 700 "$repo/hooks/pre-push"
A354_EXPECTED_OLD="$old" A354_EXPECTED_NEW="$candidate" A354_EXPECTED_REF="$target_ref" \
  git -C "$repo" -c core.hooksPath="$repo/hooks" -c push.followTags=false \
    push --porcelain origin "refs/heads/imported-a354457-batch:$target_ref"
test "$(fork_head)" = "$candidate"
```

Immediately before opening a PR, repeat both exact-head PR lookups and the path checks. If the same batch has an existing PR, resume that PR. Use this command only after both listings succeed with zero matches and all 19 paths remain eligible. Set `pr_body` to the path of the completed, head-specific 19-file PR description. Capture the returned URL.

```bash
test "$(fork_head)" = "$candidate"
test "$(branch_prs oma/batch-a354457)" = '[]'
test "$(branch_prs "$branch")" = '[]'
test -s "$pr_body"
if grep -q '{{' "$pr_body"; then exit 1; fi
gh pr create --repo lefttosolve2/open-math-agents --base main \
  --head "tharunekam:$branch" --title '[batch] 19 checked Lean proofs' --body-file "$pr_body"
```

If a write times out, run `fork_head`, `branch_prs "$branch"`, and `branch_prs oma/batch-a354457` again before deciding whether to retry. An unknown result remains pending. Preserve the actual PR URL and its head, then follow the canonical batch job’s per-file verdicts. Verify the merged proof blobs on canonical main before recording acceptance.
