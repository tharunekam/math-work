#!/usr/bin/env bash
# Archive each accepted stock run before moving to the next stage.
set -euo pipefail
worker=$(git rev-parse --show-toplevel)
cd "$worker"
w=research/math-fleet/workers/w9061567
branch=research/math-fleet/w9061567
test "$(git branch --show-current)" = "$branch"
out="$worker/verification-result"
claim="$w/CLAIM.json"
target=$(jq -er .target "$claim")
prereq=$(jq -er .prerequisite "$claim")
parent_blob=$(jq -er .prerequisite_blob "$claim")
fork=tharunekam/open-math-agents
up=lefttosolve2/open-math-agents
blob=0874bb2ebc7f4506711fad1218140bb40dc46aa6
digest=7a9c45637131bc742a0e689c02e48b402ef644356270a64e6d8c13882ed2a79f
source=924e7119022d3067c9ea3185ba5895af17459d56
warm=$(realpath -e -- "${1:?Pass the restored stock build root}")
test "$(git hash-object "$w/Target.lean")" = "$blob"

archive_accepted() {
  local dir="$1" stage="$2" base="$3" candidate="$4"
  local dest="$w/verification/stock-$stage-${base:0:12}-${candidate:0:12}"
  local checked_sha
  test "$(cat "$dir/checker.exit")" = 0
  jq -e --arg target "$target" '.file == $target and .verdict == "accepted"' "$dir/verdict.json" >/dev/null
  grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' "$dir/lean-version.txt" >/dev/null
  test "$(cat "$dir/mathlib.txt")" = 0df444a360eaa60ab8c11dca51a86af692955474
  grep -F "$digest" "$dir/input-sha256.txt" >/dev/null
  grep -F "$parent_blob" "$dir/ancestor-blobs.txt" >/dev/null
  mkdir -p "$dest"
  local file
  for file in verdict.json checker.exit checker.log command.txt lean-version.txt mathlib.txt input-sha256.txt ancestor-blobs.txt prerequisite-paths.txt started-at.txt finished-at.txt candidate.json; do
    cp "$dir/$file" "$dest/$file"
  done
  for file in driver-checkout.txt formal-conjectures.txt commit-tree-parent.txt clean-branch.txt clean-diff.txt lint.json linux-kernel.txt; do
    if test -f "$dir/$file"; then cp "$dir/$file" "$dest/$file"; fi
  done
  if test -f "$dir/clean-diff.json"; then
    jq '{base:.base_commit.sha,ahead_by,behind_by,total_commits,heads:[.commits[].sha],files:[.files[]|{filename,status,sha}]}' "$dir/clean-diff.json" > "$dest/clean-diff-summary.json"
  fi
  checked_sha=$(sha256sum "$dir/verdict.json" | cut -d ' ' -f1)
  jq -n --arg stage "$stage" --arg target "$target" --arg base "$base" --arg candidate "$candidate" --arg source "$source" --arg blob "$blob" --arg sha "$digest" --arg parent "$prereq" --arg pb "$parent_blob" --arg receipt "$checked_sha" '{stage:$stage,target:$target,base:$base,clean_commit:$candidate,worker_source_commit:$source,source_blob:$blob,source_sha256:$sha,prerequisite:$parent,prerequisite_blob:$pb,verdict_sha256:$receipt,verdict:"accepted",exit_status:0}' > "$dest/manifest.json"
  git add -- "$dest"
  if ! git diff --cached --quiet -- "$dest"; then
    git commit -m "Erdos107 H3: archive accepted $stage stock Lean verdict and full checker output, 0 sorry" -- "$dest"
  fi
  for delay in 0 2 6; do
    sleep "$delay"
    git pull --rebase origin "$branch"
    if git push origin "HEAD:refs/heads/$branch"; then
      git log -1 --format=%H -- "$dest/manifest.json" | tee "$out/$stage-archive-commit.txt"
      return 0
    fi
  done
  return 1
}

while ! test -f "$out/finished-at.txt"; do
  if test -f /tmp/w9061567-check.exit; then
    test "$(cat /tmp/w9061567-check.exit)" = 0 || { cat "$out/verdict.json"; exit 1; }
  fi
  sleep 3
done
archive_accepted "$out" initial 2e33ceb807891c1839488d793929c3b7e8d9f5a2 c966d876ba6a6f7fa7f27f9c7b223596cfc5694d
if [[ $# == 3 ]]; then
  base=$2
  candidate=$3
  [[ "$base" =~ ^[0-9a-f]{40}$ && "$candidate" =~ ^[0-9a-f]{40}$ ]]
else
  test "$#" = 1
  base=$(git ls-remote "https://github.com/$up.git" refs/heads/main | cut -f1)
  [[ "$base" =~ ^[0-9a-f]{40}$ ]]
  tree=$(gh api "repos/$up/git/commits/$base" --jq .tree.sha)
  [[ "$tree" =~ ^[0-9a-f]{40}$ ]]
  newtree=$(jq -n --arg b "$tree" --arg p "$target" --arg blob "$blob" '{base_tree:$b,tree:[{path:$p,mode:"100644",type:"blob",sha:$blob}]}' | gh api -X POST "repos/$fork/git/trees" --input - --jq .sha)
  [[ "$newtree" =~ ^[0-9a-f]{40}$ ]]
  candidate=$(jq -n --arg t "$newtree" --arg b "$base" '{tree:$t,parents:[$b],message:"Prove the eight-sign finite H3 case of Erdos 107"}' | gh api -X POST "repos/$fork/git/commits" --input - --jq .sha)
  [[ "$candidate" =~ ^[0-9a-f]{40}$ ]]
fi
printf '%s %s\n' "$base" "$candidate" | tee "$out/fresh-candidate-pins.txt"
bash "$w/verification/recheck-clean-commit.sh" "$base" "$candidate" "$warm"
dir=$(cat "$out/current-accepted-clean.txt")
test "$dir" = "$(cat "$out/current-clean-attempt.txt")"
archive_accepted "$dir" fresh "$base" "$candidate"
