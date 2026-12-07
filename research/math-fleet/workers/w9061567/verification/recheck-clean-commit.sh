#!/usr/bin/env bash
# Recheck the exact one-file submission commit in fresh upstream and formal-conjectures worktrees.
set -euo pipefail
worker=$(git rev-parse --show-toplevel)
w="$worker/research/math-fleet/workers/w9061567"
prior="$worker/verification-result"
base=${1:?Upstream base commit required}
candidate=${2:?Clean fork commit required}
warm=$(realpath -e -- "${3:?Pinned stock build directory required}")
[[ "$base" =~ ^[0-9a-f]{40}$ && "$candidate" =~ ^[0-9a-f]{40}$ ]]
claim="$w/CLAIM.json"
target=$(jq -er .target "$claim")
parent=$(jq -er .prerequisite "$claim")
blob=0874bb2ebc7f4506711fad1218140bb40dc46aa6
digest=7a9c45637131bc742a0e689c02e48b402ef644356270a64e6d8c13882ed2a79f
fc=9097e2f90e66d2f6244209cb1c07f7120d17ec53
mathlib=0df444a360eaa60ab8c11dca51a86af692955474
test "$(cat "$prior/checker.exit")" = 0
jq -e --arg t "$target" '.verdict == "accepted" and .file == $t' "$prior/verdict.json" >/dev/null
test "$(git -C "$warm/formal" rev-parse HEAD)" = "$fc"
test "$(git -C "$warm/formal/.lake/packages/mathlib" rev-parse HEAD)" = "$mathlib"
toolbin="$warm/lean-4.33.1-linux/bin"
test -x "$toolbin/lean"
test -x "$toolbin/lake"
export PATH="$toolbin:$PATH"
test "$(command -v lean)" = "$toolbin/lean"
test "$(command -v lake)" = "$toolbin/lake"
out=$(mktemp -d "$prior/fresh-$base-$candidate.XXXXXXXX")
printf '%s\n' "$out" | tee "$prior/current-clean-attempt.txt"
temp=$(mktemp -d)
git init -q "$temp/review"
cd "$temp/review"
git remote add origin https://github.com/tharunekam/open-math-agents.git
git config remote.origin.promisor true
git config remote.origin.partialclonefilter blob:none
git sparse-checkout set --cone tools data
git fetch --quiet --no-tags --depth=2 --filter=blob:none origin "$candidate"
git remote add upstream https://github.com/lefttosolve2/open-math-agents.git
git fetch --quiet --no-tags --depth=1 --filter=blob:none upstream "$base"
test "$(git rev-parse "$candidate^")" = "$base"
test "$(git cat-file -p "$candidate" | grep -c '^parent ')" = 1
git checkout -q -b batch/w9061567-erdos107-h3 "$candidate"
test "$(git rev-parse HEAD)" = "$candidate"
test "$(git diff --name-status "$base" HEAD)" = "$(printf 'A\t%s' "$target")"
git diff --check "$base" HEAD
git diff --numstat "$base" HEAD > "$out/clean-diff.txt"
git restore --source=HEAD --worktree --ignore-skip-worktree-bits -- "$target"
test "$(git hash-object "$target")" = "$blob"
cmp "$target" "$w/Target.lean"
echo "$digest  $target" | sha256sum -c -
test "$(git rev-parse "HEAD:$parent")" = "$(jq -r .prerequisite_blob "$claim")"
test "$(jq -r .meta.upstreamCommit data/catalog.json)" = "$fc"
python3 -I tools/proof_checkout.py --prerequisites "$target" > "$out/prerequisite-paths.txt"
while IFS= read -r p; do
  if test -n "$(git ls-tree HEAD -- "$p")"; then
    git restore --ignore-skip-worktree-bits --source=HEAD --worktree -- "$p"
    git ls-tree HEAD -- "$p"
  fi
done < "$out/prerequisite-paths.txt" > "$out/ancestor-blobs.txt"
test -z "$(git status --porcelain)"
git rev-parse HEAD "HEAD^{tree}" HEAD^ > "$out/commit-tree-parent.txt"
git branch --show-current > "$out/clean-branch.txt"
sha256sum tools/check.sh tools/lint.py tools/oma_stage.lean tools/proof_checkout.py data/catalog.json "$target" > "$out/input-sha256.txt"
jq -n --arg target "$target" --arg head "$candidate" --arg base "$base" --arg sha "$digest" --arg blob "$blob" --arg fc "$fc" --arg ml "$mathlib" '{target:$target,candidate:$head,base:$base,sha256:$sha,proof_blob:$blob,formal_conjectures:$fc,mathlib:$ml}' > "$out/candidate.json"
git -C "$warm/formal" worktree add -q --detach "$temp/formal" "$fc"
mkdir -p "$temp/formal/.lake"
ln -s "$warm/formal/.lake/packages" "$temp/formal/.lake/packages"
test ! -e "$temp/formal/.lake/build"
export OMA_FC="$temp/formal"
git -C "$OMA_FC" rev-parse HEAD > "$out/formal-conjectures.txt"
git -C "$OMA_FC/.lake/packages/mathlib" rev-parse HEAD > "$out/mathlib.txt"
lean --version | tee "$out/lean-version.txt"
grep -F "version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6" "$out/lean-version.txt"
date -u +%FT%TZ > "$out/started-at.txt"
echo "bash tools/check.sh $target $out/verdict.json" | tee "$out/command.txt"
rc=0
bash tools/check.sh "$target" "$out/verdict.json" > "$out/checker.log" 2>&1 || rc=$?
cat "$out/checker.log"
printf '%s\n' "$rc" | tee "$out/checker.exit"
date -u +%FT%TZ > "$out/finished-at.txt"
cat "$out/verdict.json"
test "$rc" = 0
jq -e --arg t "$target" '.verdict == "accepted" and .file == $t' "$out/verdict.json"
printf '%s\n' "$out" > "$prior/current-accepted-clean.txt"
