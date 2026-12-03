#!/usr/bin/env bash
# Designated fleet publisher. One proof, one deterministic fork ref, one canonical batch PR.
set -euo pipefail
stop() { printf '%s\n' "$*" >&2; exit 1; }
[[ $# == 0 || ( $# == 1 && $1 == --verify-only ) ]] || stop 'Usage: bash publish.sh [--verify-only]'
mode=${1:-publish}
run_id=47075019958
packet=$(cd -- "$(dirname -- "$0")" && pwd)
owner=tharunekam
repo=lefttosolve2/open-math-agents
fork=$owner/open-math-agents
research=$owner/math-work
target=Erdos7.erdos_7.R3.H4
proof=proofs/$target.lean
blob=5c046e3770700e83f0bd8dd801ddf6fc149b2499
digest=bee86a656e6b72ba80b7776fb528fbaded18c83e92c9ba99f022eca459e80fb1
checked_head=73948af05ef0dbf4b1210f001020347b1e52b738
checked_base=e78d79f03103d792dd520dc4a434a1c64bef6240
branch=math-fleet/proof/e6998235ab1c37a83c2c054dfab4d49c6f2d688907ed1c9b15dae58641a3ca5e
title='[batch] Prove the odd covering construction for Erdős 7, R3.H4'
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
export GIT_TERMINAL_PROMPT=0 GH_HOST=github.com
[[ $(git hash-object "$packet/$proof") == "$blob" && $(git hash-object -t commit "$packet/official/candidate-commit.txt") == "$checked_head" ]] || stop 'Candidate Git object mismatch.'
(cd "$packet" && sha256sum --check --status <<SUMS
$digest  $proof
6ec01a423a851de8b59d48f7e4b9b925d8cd0487335ff46cc5b78fed7e21d69a  official/base-inputs.json
SUMS
) || stop 'Candidate or bound-input manifest differs.'
# The preserved ZIP digest is the authenticated GitHub artifact digest observed at
# run 47075019958, attempt 1, worker head bbb0e9e. Works after artifact retention expires.
artifact_id=15703724154
zip_sha=d0d986afb466167d12a44371f3821bff8e84eea375d2972d316872dbf59a68c0
attempt=1
evidence_head=bbb0e9e7310dfcacd975ccd0e2c59cf94b32db90
cd "$scratch"
cp "$packet/hosted-ci-47075019958/w03-erdos7-covering-verification-1.zip" artifact.zip
echo "$zip_sha  artifact.zip" | sha256sum --check --status || stop 'The preserved ZIP differs from the authenticated Actions artifact.'
python3 -I - "$packet" "$proof" "$blob" "$digest" "$checked_head" "$checked_base" "$run_id" "$attempt" "$evidence_head" "$target" > inputs.tsv <<'PY'
import hashlib, json, pathlib, re, sys, zipfile
packet, path, blob, sha, head, base, run, attempt, evidence, target = sys.argv[1:]
def need(ok, message):
    if not ok:
        raise SystemExit(message)
def digest(data):
    return hashlib.sha256(data).hexdigest()
with zipfile.ZipFile("artifact.zip") as z:
    names = z.namelist()
    need(len(names) == len(set(names)), "Duplicate entries in artifact ZIP.")
    raw, binding = z.read("verdict.json"), z.read("inputs.json")
    verdict, inputs, receipt = json.loads(raw), json.loads(binding), json.loads(z.read("receipt.json"))
    lint = json.loads(z.read("lint.json"))
    need(z.read("check.exit").strip() == b"0" and z.read("formal-commit").strip() == b"9097e2f90e66d2f6244209cb1c07f7120d17ec53"
         and b"819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in z.read("toolchain.txt"), "Runner exit or toolchain mismatch.")
cand = inputs["local_candidate"]
need(cand == receipt["candidate"] and cand["head"] == head and cand["base"] == base and
     cand["proof"] == dict(path=path, bytes=12554, blob=blob, sha256=sha, matches_git_bytes=True), "Checked candidate mismatch.")
need(inputs["evidence_head"] == receipt["evidence_head"] == evidence and inputs["actions_run_id"] == run
     and inputs["evidence_repository"] == "tharunekam/math-work" and inputs["run_attempt"] == receipt["run_attempt"] == attempt
     and receipt["actions_run"] == "https://github.com/tharunekam/math-work/actions/runs/" + run, "Run provenance mismatch.")
need(receipt["checker_exit"] == receipt["harness_exit"] == 0 and receipt["inputs_sha256"] == digest(binding)
     and receipt["raw_sha256"]["verdict.json"] == digest(raw) and receipt["official_verdict"] == verdict, "Receipt digest or exit mismatch.")
for key, expected in dict(file=path, problem=target, ok=True, errors=[], polarity="proof", theorem="OMA.solution",
                          target="OMA.R_Erdos7_erdos_7_R3.H4", prerequisite="reductions/Erdos7.erdos_7.R3.lean").items():
    need(lint[key] == verdict[key] == expected, "Unexpected lint/checker field: " + key)
need(verdict["verdict"] == "accepted", "The official checker did not accept this file.")
audit = re.search(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", verdict["log"])
need(audit and set(filter(None, map(str.strip, audit[1].split(",")))) <= {"propext","Classical.choice","Quot.sound"}, "Axiom audit failed.")
manifest = json.loads((pathlib.Path(packet)/"official/base-inputs.json").read_bytes())
expected = [dict(entry, matches_git_bytes=True) for entry in manifest["bound_inputs"]]
need(inputs["bound_canonical_inputs"] == expected, "Canonical input manifest mismatch.")
for item in expected:
    print(item["blob"], item["path"])
PY

if [[ $mode == --verify-only ]]; then
  printf 'Accepted official receipt, run %s, artifact %s, checked head %s, proof %s\n' "$run_id" "$artifact_id" "$checked_head" "$digest"
  exit 0
fi
[[ $(gh api user --jq .login) == "$owner" ]] || stop "The designated submission account is $owner."
git init --quiet
git remote add upstream "https://github.com/$repo.git"
git remote add fork "https://github.com/$fork.git"
git config --local credential.https://github.com.helper ''
git config --local --add credential.https://github.com.helper '!gh auth git-credential'
tip() { git ls-remote --heads "$1" "refs/heads/$2" | cut -f1; }
record() {
  python3 -I - "$packet" "$target" "$proof" "$blob" "$digest" "$branch" "$checked_head" "$checked_base" "$run_id" "$artifact_id" "$zip_sha" "$@" <<'PY'
import datetime, json, os, pathlib, sys, tempfile
packet, target, path, blob, sha, branch, checked, checked_base, run, artifact, archive_sha, stage, head, base, url, merged = sys.argv[1:]
data = dict(observed_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), stage=stage,
            target=target, fork="tharunekam/open-math-agents", branch=branch, proof_file=path, proof_blob=blob,
            proof_sha256=sha, checked_head=checked, checked_base=checked_base, published_head=head, published_base=base,
            original_checker_ran_on_published_head=head == checked, actions_run="https://github.com/tharunekam/math-work/actions/runs/"+run,
            artifact_id=artifact, artifact_sha256=archive_sha, upstream_pr=url or None, merged_at=merged or None)
with tempfile.NamedTemporaryFile("w", dir=packet, delete=False) as f:
    json.dump(data, f, indent=2)
    f.write("\n")
os.replace(f.name, pathlib.Path(packet)/"PUBLISH_RESULT.json")
PY
}
verify_inputs() {
  local rev=$1 expected path
  while read -r expected path; do
    [[ $(git rev-parse "$rev:$path") == "$expected" ]] || stop "Changed canonical input $path. Recheck against current main."
  done < inputs.tsv
}
verify_diff() {
  local rev=$1 parent=$2
  [[ $(git rev-list --parents -n1 "$rev") == "$rev $parent" && $(git diff-tree --no-commit-id --name-status -r "$parent" "$rev") == $'A\t'"$proof" && $(git rev-parse "$rev:$proof") == "$blob" ]] || stop 'Expected a single-parent commit adding only the exact proof.'
}
reconcile_own_pr() {
  local rows n tip_sha parent changes url state merged
  rows=$(gh api --method GET "repos/$repo/pulls" -f state=all -f base=main -f "head=$owner:$branch" \
    --jq '.[] | [.number,.head.sha,.html_url,.state,(.merged_at // "-")] | @tsv')
  [[ -n $rows ]] || return 0
  while IFS=$'\t' read -r n tip_sha url state merged; do
    [[ $tip_sha == "$checked_head" ]] || stop "Existing PR uses a different head at $url. Verify that exact head and its authorization."
    changes=$(gh api --paginate "repos/$repo/pulls/$n/files" --jq '.[] | [.status,.filename,.sha] | @tsv')
    [[ $changes == $'added\t'"$proof"$'\t'"$blob" ]] || stop "Unexpected changed files in $url"
    [[ $state == open || $merged != - ]] || stop "Closed, unmerged filing on the designated ref: $url"
    git fetch -q --filter=blob:none --no-tags --depth=2 upstream "refs/pull/$n/head"
    [[ $(git rev-parse FETCH_HEAD) == "$tip_sha" ]] || stop 'PR head changed during reconciliation.'
    parent=$(git rev-parse "$tip_sha^")
    verify_diff "$tip_sha" "$parent"
    verify_inputs "$parent"
    if [[ $merged == - ]]; then record pr_open "$tip_sha" "$parent" "$url" ''
    else record pr_merged "$tip_sha" "$parent" "$url" "$merged"; fi
    printf '%s %s %s\n' "$state" "$tip_sha" "$url"
    exit 0
  done <<< "$rows"
}
reconcile_own_pr
git fetch -q --filter=blob:none --no-tags --depth=1 upstream "$checked_base"
[[ $(git rev-parse FETCH_HEAD) == "$checked_base" && -z $(git ls-tree "$checked_base" -- "$proof") ]] || stop 'Unexpected canonical source parent.'
verify_inputs "$checked_base"
git read-tree "$checked_base"
[[ $(git hash-object -w "$packet/$proof") == "$blob" ]] || stop 'Proof changed while constructing the clean branch.'
git update-index --add --cacheinfo "100644,$blob,$proof"
tree=$(git write-tree --missing-ok)
head=$(git hash-object -w -t commit "$packet/official/candidate-commit.txt")
[[ $head == "$checked_head" && $(git rev-parse "$head^{tree}") == "$tree" ]] || stop 'The exact checked Git commit could not be reconstructed.'
verify_diff "$head" "$checked_base"
prior=$(tip fork "$branch")
[[ -z $prior || $prior == "$head" ]] || stop "The deterministic branch already points to $prior. Reconcile its owner and checker evidence before any new write."

# Prove this same checked commit still contributes exactly one clean addition.
# A rebase would produce a different head and require its own checker run and intent.
current_canonical() {
  local canonical status existing kind
  git fetch -q --filter=blob:none --no-tags --depth=1 upstream refs/heads/main || stop 'Fresh canonical fetch failed.'
  canonical=$(git rev-parse FETCH_HEAD) || stop 'Could not read the latest canonical commit.'
  existing=$(git ls-tree "$canonical" -- "$proof") || stop 'Could not read the exact proof path on canonical main.'
  kind=$(git cat-file -t "$canonical:proofs") || stop 'Could not read the canonical proof directory.'
  [[ -z $existing && $kind == tree ]] || stop "Current canonical main already contains or obstructs $proof."
  verify_inputs "$canonical"
  if [[ $canonical != "$checked_base" ]]; then
    status=$(gh api "repos/$repo/compare/$checked_base...$canonical?per_page=1" --jq .status)
    [[ $status == ahead || $status == identical ]] || stop 'The checked parent is outside current canonical main history.'
  fi
  printf '%s\n' "$canonical"
}
current=$(current_canonical)

# The desk's path index covers existing bulk PRs. Reconcile updates since its timestamp
# against actual changed files, including opaque batch titles and all PR states.
filing_gate() {
  local since=${1:-}
  curl --fail --silent --show-error --max-time 25 --get 'https://lefttosolve.com/api/pending' \
      -H 'Cache-Control: no-cache' --data-urlencode view=earliest --data-urlencode "paths=$proof" \
      --data-urlencode "by=$owner" -o desk.json
  python3 -I - "$target" "$proof" "$repo" "$since" <<'PY'
import datetime, json, subprocess, sys
target, path, repo, since = sys.argv[1:]
def gh(*args):
    return json.loads(subprocess.check_output(["gh", "api", *args]))
def dt(s):
    return datetime.datetime.fromisoformat(s.replace("Z", "+00:00"))
desk = json.load(open("desk.json"))
cutoff = max(dt(desk["asOf"]), dt(since)) if since else dt(desk["asOf"])
if cutoff > datetime.datetime.now(datetime.timezone.utc) or not isinstance(desk["earliest"], dict):
    raise SystemExit("Invalid desk timestamp or exact-path map.")
checked = set()
def inspect(n):
    if n in checked:
        return
    checked.add(n)
    pr = gh(f"repos/{repo}/pulls/{n}")
    if pr["base"]["ref"] != "main":
        return
    if pr["changed_files"] > 3000:
        raise SystemExit("Changed-file API cannot establish the complete diff for " + pr["html_url"])
    pages = gh("--paginate", "--slurp", f"repos/{repo}/pulls/{n}/files?per_page=100")
    files = [f for page in pages for f in page]
    if len(files) != pr["changed_files"]:
        raise SystemExit("Incomplete changed-file readback for " + pr["html_url"])
    if any(f["filename"] == path and f["status"] != "removed" for f in files):
        if pr["state"] == "open" or pr["merged_at"]:
            raise SystemExit("Existing open or merged exact-path filing: " + pr["html_url"])
        print("Previous closed, unmerged filing:", pr["html_url"], file=sys.stderr)
for key in (path, target):
    if key in desk["earliest"]:
        inspect(desk["earliest"][key]["pr"])
# Search target and its parent together, across open, closed, and merged PRs.
if not since:
    query = f'repo:{repo} is:pr "{target.rsplit(".",1)[0]}"'
    pages = gh("--paginate", "--slurp", "--method", "GET", "search/issues", "-f", "q="+query, "-f", "per_page=100")
    hits = [h for page in pages for h in page["items"]]
    if any(page["incomplete_results"] for page in pages) or len(hits) != pages[0]["total_count"]:
        raise SystemExit("Incomplete all-state PR search.")
    for hit in hits:
        inspect(hit["number"])
query = """query($cursor:String){repository(owner:"lefttosolve2",name:"open-math-agents"){
 pullRequests(first:40,after:$cursor,orderBy:{field:UPDATED_AT,direction:DESC},states:[OPEN,CLOSED,MERGED]){
 pageInfo{hasNextPage endCursor} nodes{number updatedAt baseRefName files(first:100){nodes{path} pageInfo{hasNextPage}}}}}}"""
cursor = None
while True:
    args = ["graphql", "-f", "query="+query]
    if cursor:
        args += ["-f", "cursor="+cursor]
    page = gh(*args)["data"]["repository"]["pullRequests"]
    for pr in page["nodes"]:
        if dt(pr["updatedAt"]) >= cutoff and pr["baseRefName"] == "main":
            changed = pr["files"]
            if changed["pageInfo"]["hasNextPage"] or any(f["path"] == path for f in changed["nodes"]):
                inspect(pr["number"])
    if any(dt(pr["updatedAt"]) < cutoff for pr in page["nodes"]) or not page["pageInfo"]["hasNextPage"]:
        break
    cursor = page["pageInfo"]["endCursor"]
PY
}
authorize() {
  gh api --method GET "repos/$research/contents/research/math-fleet/CONTROL.json" -f ref=math-fleet-control \
    -H 'Accept: application/vnd.github.raw+json' > control.json
  python3 -I - "$target" "$digest" "$checked_head" "$branch" <<'PY'
import datetime, json, sys
target, sha, head, branch = sys.argv[1:]
state = json.load(open("control.json"))
intent = state["targets"][target]["publish_intent"]
worker = state["workers"][intent["worker"]]["lease"] if intent else None
lease = state["targets"][target]["lease"]
def live(d):
    return datetime.datetime.fromisoformat(d["expires_at"].replace("Z", "+00:00")) > datetime.datetime.now(datetime.timezone.utc)
if not (intent and worker and lease and intent["state"] == "authorized" and intent["target"] == target and intent["proof_sha256"] == sha
        and intent["head_sha"] == head and intent["branch"] == branch and live(intent) and live(worker) and live(lease)
        and all(worker.get(k) == intent[k] for k in ["target", "run_id", "worker_generation"])
        and all(lease.get(k) == intent[k] for k in ["target", "run_id", "worker_generation", "target_generation"])):
    raise SystemExit("Missing live coordinator authorization for this exact checked artifact and designated branch.")
PY
}
[[ $(gh api "repos/$fork/actions/permissions" --jq .enabled) == false ]] || stop 'Submission fork Actions must be disabled.'
start=$(date -u '+%Y-%m-%dT%H:%M:%SZ')
filing_gate
authorize
[[ $(tip upstream main) == "$current" ]] || current=$(current_canonical)
if [[ -z $prior ]]; then
  # Expect the branch to be absent atomically, including between the lookup and push.
  git push --force-with-lease="refs/heads/$branch:" fork "$head:refs/heads/$branch" || true
fi
[[ $(tip fork "$branch") == "$head" ]] || stop 'Fork write unconfirmed. Reconcile the named ref before retrying.'
record fork_pushed "$head" "$checked_base" '' ''
reconcile_own_pr
filing_gate "$start"
authorize
[[ $(tip upstream main) == "$current" ]] || current=$(current_canonical)
[[ $(tip fork "$branch") == "$head" ]] || stop 'Fork ref changed. Reconcile before filing.'
cp "$packet/PR_BODY.md" pr-body.md
printf '\nThe submitted head is `%s`, with canonical parent `%s`. Preflight found the exact proof path available on canonical main `%s`.\n' "$head" "$checked_base" "$current" >> pr-body.md
gh pr create --repo "$repo" --base main --head "$owner:$branch" --title "$title" --body-file pr-body.md || true
reconcile_own_pr
stop 'PR write unconfirmed. Preserve the fork ref and check its all-state PR history before retrying.'
