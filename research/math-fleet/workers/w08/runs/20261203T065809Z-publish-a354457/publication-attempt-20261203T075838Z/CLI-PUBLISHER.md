# Publish the existing OEIS A354457 branch

**Manual publication is on hold.** The active worker is preparing a transfer to the scheduled macOS publisher. The commands below preserve the existing-branch contingency procedure; use them only if responsibility is explicitly returned to a sole human CLI publisher. [Publication lane status](../publication-lane-transition.json)

The one-proof branch already exists on `tharunekam/open-math-agents` at `a3d851ac1a328e9df0c71d6fa2b1545af716beb1`. The GitHub integration returned HTTP 403 when opening the canonical PR. The compare page returned HTTP 502 and then displayed a comparison timeout without a submission control. Use one publisher authenticated as `tharunekam` for this existing branch. Coordinate with the active w08 owner before a manual submission. If a subsequent publisher-ready handoff has transferred responsibility to the scheduled publisher, reconcile with that publication lane first.

The target is `proofs/oeis-a354457.lean`, SHA-256 `106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d`. The official checker accepted it at local execution commit `3152506c920db7440af5914a2b169a746038f71b` with exit 0. Independent review verified all 104 materialized inputs against the public submission head, including paths, modes and bytes. Canonical per-file CI and merge remain pending. [Approved PR description](https://github.com/tharunekam/math-work/blob/667c94c19cab6b156db3f01bf065acddd2e4c8a9/research/math-fleet/workers/w08/runs/20261203T065809Z-publish-a354457/single-pr-body-ready.md)

## Check and open the PR

Use Bash, Git, Python 3, and an authenticated GitHub CLI. Check canonical main, pending proof paths and any other open A354457 submissions for a collision first. These commands read the existing fork branch and all canonical PRs for that exact head. A changed SHA, a failed lookup, or an existing closed PR requires reconciliation. Continue any existing open PR.

```bash
set -euo pipefail
test "$(gh api user --jq .login)" = tharunekam
branch=oma/batch-a354457
expected=a3d851ac1a328e9df0c71d6fa2b1545af716beb1
upstream=lefttosolve2/open-math-agents
worker_commit=667c94c19cab6b156db3f01bf065acddd2e4c8a9
body_path=research/math-fleet/workers/w08/runs/20261203T065809Z-publish-a354457/single-pr-body-ready.md
body_file=$(mktemp)
trap 'rm -f "$body_file"' EXIT
fork_head() {
  git ls-remote --exit-code --heads https://github.com/tharunekam/open-math-agents.git "refs/heads/$branch" | cut -f1
}
existing_prs() {
  gh api --method GET --paginate --slurp "repos/$upstream/pulls" \
    -f state=all -f "head=tharunekam:$branch" -f per_page=100 \
    --jq '[.[][] | {number,html_url,state,merged_at,head:.head.sha,base:.base.ref}]'
}
test "$(fork_head)" = "$expected"
seen=$(existing_prs)
printf '%s\n' "$seen"
test "$seen" = '[]'
gh api --method GET -H 'Accept: application/vnd.github.raw+json' \
  "repos/tharunekam/math-work/contents/$body_path" -f "ref=$worker_commit" > "$body_file"
python3 - "$body_file" <<'PY'
import hashlib, pathlib, sys
data = pathlib.Path(sys.argv[1]).read_bytes()
if hashlib.sha256(data).hexdigest() != "cf9781f4e777659e863c26a4e5174f108199490a91beea6d2c1051824a941dee":
    raise SystemExit("The fetched PR description differs from the approved bytes.")
PY
test "$(fork_head)" = "$expected"
test "$(existing_prs)" = '[]'
gh pr create --repo "$upstream" --base main --head "tharunekam:$branch" \
  --title '[batch] Prove OEIS A354457' --body-file "$body_file"
```

After an ambiguous response or timeout, run `fork_head` and `existing_prs` before considering any retry. A confirmed PR provides the canonical URL. Follow its A354457 file verdict and verify the actual proof blob on canonical main before recording acceptance. Keep A354457 out of any overlapping 19-file batch, and retain the two independent exclusions for A172125 H1 and LatinSquare.growthRateZn H1 already covered by #185742 and #183710.
