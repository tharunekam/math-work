#!/usr/bin/env bash
# Run inside Ubuntu WSL2 with the Linux release used by the other stock checks.
set -euo pipefail
workspace=$(cd "$1" && pwd)
result="$workspace/verification-result"
claim="$workspace/research/math-fleet/workers/w9061567/CLAIM.json"
target=$(jq -er .target "$claim")
prerequisite=$(jq -er .prerequisite "$claim")
base=2e33ceb807891c1839488d793929c3b7e8d9f5a2
source=c966d876ba6a6f7fa7f27f9c7b223596cfc5694d
fc_commit=9097e2f90e66d2f6244209cb1c07f7120d17ec53
mathlib_commit=0df444a360eaa60ab8c11dca51a86af692955474
proof_blob=0874bb2ebc7f4506711fad1218140bb40dc46aa6
proof_digest=7a9c45637131bc742a0e689c02e48b402ef644356270a64e6d8c13882ed2a79f
case_root=$(mktemp -d)
cd "$case_root"
uname -a | tee "$result/linux-kernel.txt"
df -h . | tee "$result/disk.txt"
test "$(uname -m)" = x86_64
test "$(git hash-object "$result/submission.lean")" = "$proof_blob"
echo "$proof_digest  $result/submission.lean" | sha256sum -c -
test "$(wc -c < "$result/submission.lean")" -eq 451114
jq -e --arg t "$target" --arg s "$source" --arg b "$base" --arg blob "$proof_blob" '
  .base_commit.sha == $b and .ahead_by == 1 and .behind_by == 0 and .total_commits == 1
  and .commits[0].sha == $s and (.files | length) == 1 and .files[0].filename == $t
  and .files[0].sha == $blob and .files[0].status == "added"' "$result/clean-diff.json"

fetch_pin() {
  local dir="$1" url="$2" rev="$3"
  shift 3
  git init -q "$dir"
  git -C "$dir" remote add origin "$url"
  if (($#)); then
    git -C "$dir" config remote.origin.promisor true
    git -C "$dir" config remote.origin.partialclonefilter blob:none
    git -C "$dir" sparse-checkout set --cone "$@"
  fi
  local options=(--no-tags --depth=1)
  if (($#)); then options+=(--filter=blob:none); fi
  for delay in 0 4 12; do
    sleep "$delay"
    if git -C "$dir" fetch "${options[@]}" origin "$rev"; then break; fi
  done
  git -C "$dir" checkout -q --detach "$rev"
  test "$(git -C "$dir" rev-parse HEAD)" = "$rev"
}

fetch_pin canonical https://github.com/lefttosolve2/open-math-agents.git "$base" tools data
fetch_pin formal https://github.com/google-deepmind/formal-conjectures.git "$fc_commit"
test "$(jq -r .meta.upstreamCommit canonical/data/catalog.json)" = "$fc_commit"
test "$(cat formal/lean-toolchain)" = leanprover/lean4:v4.33.1
test "$(git -C canonical rev-parse "HEAD:$prerequisite")" = "$(jq -r .prerequisite_blob "$claim")"
(
  cd canonical
  python3 -I tools/proof_checkout.py --prerequisites "$target" > "$result/prerequisite-paths.txt"
  while IFS= read -r p; do
    if test -n "$(git ls-tree HEAD -- "$p")"; then
      git restore --ignore-skip-worktree-bits --source=HEAD --worktree -- "$p"
      git ls-tree HEAD -- "$p"
    fi
  done < "$result/prerequisite-paths.txt" > "$result/ancestor-blobs.txt"
  mkdir -p proofs
  cp "$result/submission.lean" "$target"
  sha256sum tools/check.sh tools/lint.py tools/oma_stage.lean data/catalog.json "$target" > "$result/input-sha256.txt"
  python3 -I tools/lint.py "$target" data/catalog.json | tee "$result/lint.json"
)

archive=lean-4.33.1-linux.tar.zst
curl -fsSL --retry 5 --retry-all-errors "https://github.com/leanprover/lean4/releases/download/v4.33.1/$archive" -o "$archive"
echo "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  $archive" | sha256sum -c -
tar --zstd -xf "$archive"
rm "$archive"
export PATH="$case_root/lean-4.33.1-linux/bin:$PATH"
lean --version | tee "$result/lean-version.txt"
grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 "$result/lean-version.txt"
(
  cd formal
  for n in 1 2 3; do
    if lake exe cache get > "$result/cache.log" 2>&1; then break; fi
    if [[ "$n" == 3 ]]; then tail -60 "$result/cache.log"; exit 1; fi
    sleep 5
  done
)
git -C formal/.lake/packages/mathlib rev-parse HEAD | tee "$result/mathlib.txt"
test "$(cat "$result/mathlib.txt")" = "$mathlib_commit"
export OMA_FC="$case_root/formal"
cd canonical
echo "bash tools/check.sh $target $result/verdict.json" | tee "$result/command.txt"
rc=0
bash tools/check.sh "$target" "$result/verdict.json" > "$result/checker.log" 2>&1 || rc=$?
cat "$result/checker.log"
printf '%s\n' "$rc" | tee "$result/checker.exit"
cat "$result/verdict.json"
test "$rc" = 0
jq -e --arg t "$target" '.file == $t and .verdict == "accepted"' "$result/verdict.json"
