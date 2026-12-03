# Publish the verified five-file batch from the local bundle

The bundle contains one prepared commit, three changed trees and the five exact Lean blobs. Its sole prerequisite is canonical commit `c3308c34b32c8c0925d5e6f1b8940b8ce2cf6886`. All five files have actual official accepted receipts: leaf [47052755983](https://github.com/tharunekam/math-work/actions/runs/47052755983) and four strict reduction checks [47055388015](https://github.com/tharunekam/math-work/actions/runs/47055388015). `bundle-preflight.json` records the source/receipt hashes and the checks against that base. No fork push or PR creation was performed by the local bundle preparation.

- Submission commit: `0d745c75195f25ffb7575c302a19afb3e843337c`
- Submission tree: `67ec518b29b315585fd0cd842c9262a576084f0e`
- Bundle SHA256: `960387766cd36d0bed6fbb392b5ec94ba966b3d20def0dad38f99ac98264c6fc`
- Branch: `math-fleet/proof/c1043e9be8a00d97fd1655a544e9322442d58aef74f658e2f326557127884bb5`

## Coordinator and duplicate reconciliation

Before the publishing commands, the designated publisher must use the original math-work coordinator against current `math-fleet-control:research/math-fleet/CONTROL.json`, preserve the current worker/target fence, and reconcile any unresolved earlier publish intent using fresh exact-branch and exact-head PR observations. The exact candidate was already recorded as `official_checked` at control commit `ad4d2e14144fa155a37b392eaa9410c5e06dceeb` (see `registry-handoff.json`). Verify that the current record still identifies this exact commit and receipt binding; reuse that valid record rather than overwriting a newer submission. After acquiring current ownership, obtain `authorize_publish` with a fresh nonce through the required CAS and readback. Planning alone does not commit coordinator state. Do not reuse an expired generation or mutate an unresolved artifact under an old intent.

The four reductions also occur in the original 54-file branch `oma/batch-20261203-041200-c20e`. Reconcile that branch and any existing PR before filing this smaller batch. Reuse an existing matching submission; if this batch is chosen, keep the old publisher from filing those same four paths again. The official pending-order service's HTTP 403 is advisory unavailability and does not establish an empty queue.

## Import and inspect locally

Use an authenticated CLI environment. Set `pub` to this handoff directory if it was moved. These commands make a separate local checkout; they do not push.

```bash
set -euo pipefail
pub='/workspace/scratch/cbfd38c57a6f/math-work-w10/research/math-fleet/workers/w10/runs/20261203-publication-recovery/publication'
base='c3308c34b32c8c0925d5e6f1b8940b8ce2cf6886'
commit='0d745c75195f25ffb7575c302a19afb3e843337c'
branch='math-fleet/proof/c1043e9be8a00d97fd1655a544e9322442d58aef74f658e2f326557127884bb5'
test "$(gh api user --jq .login)" = tharunekam
(cd "$pub" && sha256sum --check bundle.sha256)
git init oma-green14-publication
cd oma-green14-publication
git remote add upstream https://github.com/lefttosolve2/open-math-agents.git
git remote add fork https://github.com/tharunekam/open-math-agents.git
git fetch --depth=1 --no-tags --filter=blob:none upstream main
git cat-file -e "$base^{commit}" || git fetch --depth=1 --no-tags --filter=blob:none upstream "$base"
git bundle verify "$pub/green14-five-file-submission.bundle"
git fetch "$pub/green14-five-file-submission.bundle" "refs/heads/$branch:refs/heads/$branch"
test "$(git rev-parse "refs/heads/$branch")" = "$commit"
git diff --name-status "$base" "$commit"
```

The diff must contain exactly the five added paths in `bundle-preflight.json`. Recheck the consumed inputs and path occupancy against the fetched current main before using the saved receipts:

```bash
python3 - "$pub/bundle-preflight.json" <<'PYCHECK'
import json, re, subprocess, sys
from pathlib import PurePosixPath
r = json.load(open(sys.argv[1]))
def tree(*paths):
    out = subprocess.check_output(['git', 'ls-tree', '-rz', 'refs/remotes/upstream/main', '--', *paths])
    rows = {}
    for raw in out.split(b'\0'):
        if raw:
            meta, path = raw.split(b'\t', 1)
            rows[path.decode()] = meta.decode().split()[2]
    return rows
trusted = r['trusted_input_comparison']
actual = tree(*(x['path'] for x in trusted))
assert all(actual.get(x['path']) == x['checked_blob'] for x in trusted), 'checker or canonical ancestor changed'
assert not tree(*r['candidate_paths_absent_at_base']), 'candidate path is now present; reconcile it'
assert not tree(*r['ancestor_proofs_absent_at_base']), 'an ancestor proof is now present; reconcile it'
canonical = tree('reductions/')
for mapping in r['module_mappings']:
    matches = [p for p in canonical if p.endswith('.lean') and
               'OMAReductions.R_' + re.sub(r'[^A-Za-z0-9]', '_', PurePosixPath(p).stem) == mapping['module']]
    assert matches == mapping['canonical_matches'], 'module mapping changed'
print('Current consumed inputs, module mappings and path occupancy match the saved check.')
PYCHECK
```

If these checks fail, retain the bundle and reconcile/recheck the changed state before publishing. They do not renew a coordinator lease or publish intent.

## Push explicitly and reconcile the upstream PR

Run this section only while the current coordinator intent authorizes this exact commit and the duplicate reconciliation above is complete. The exact PR lookup includes closed PRs so an ambiguous previous response cannot create a duplicate.

```bash
gh api --method GET repos/lefttosolve2/open-math-agents/pulls   -f state=all -f head="tharunekam:$branch" -f base=main -f per_page=100   --paginate --jq '.[] | {number,html_url,state,merged_at,head: .head.sha}'   > "$pub/cli-pr-before.jsonl"
cat "$pub/cli-pr-before.jsonl"
test ! -s "$pub/cli-pr-before.jsonl"
remote_head="$(git ls-remote --heads fork "refs/heads/$branch" | cut -f1)"
test -z "$remote_head" || test "$remote_head" = "$commit"
push_status=0
git push fork "$commit:refs/heads/$branch" || push_status=$?
printf '%s\n' "$push_status" > "$pub/cli-push-exit-code.txt"
test "$(git ls-remote --heads fork "refs/heads/$branch" | cut -f1)" = "$commit"
pr_status=0
gh pr create --repo lefttosolve2/open-math-agents --base main   --head "tharunekam:$branch" --title "$(cat "$pub/pr-title.txt")"   --body-file "$pub/pr-body.md" > "$pub/cli-pr-create.stdout.log"   2> "$pub/cli-pr-create.stderr.log" || pr_status=$?
printf '%s\n' "$pr_status" > "$pub/cli-pr-create-exit-code.txt"
gh api --method GET repos/lefttosolve2/open-math-agents/pulls   -f state=all -f head="tharunekam:$branch" -f base=main -f per_page=100   --paginate --jq '.[] | {number,html_url,state,merged_at,head: .head.sha}'   > "$pub/cli-pr-after.jsonl"
cat "$pub/cli-pr-after.jsonl"
```

A nonempty first lookup requires reconciling that existing PR rather than running the create command. If a push or create response times out, the readback above determines what happened; do not retry a write until complete fresh lookup evidence is recorded through `reconcile_publish`. Stop if that lookup is unavailable. Record `submitted` only for the matching PR and exact commit, then preserve its URL for follow-through. Record canonical acceptance only after an actual upstream merge and accepted checks.
