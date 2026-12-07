#!/usr/bin/env bash
# Isolated Linux workspace, GitHub worker checkout, Git, curl, and jq.
set -euo pipefail
worker_repo=$(git rev-parse --show-toplevel)
branch='research/math-fleet/w9061563'
worker='research/math-fleet/workers/w9061563'
target='Erdos13.erdos_13.variants.general.R2.H4.R1.H1'
candidate='858f151adb35ac7409663133d9415216dd9edd96'
digest='686bf044c545b4c559d332542bf38b834c887bcad71a709ec3361a1d0c8a418f'
first_base='a70c833f611dce032da1f20f5d94ffe4f0662726'
canonical='https://github.com/lefttosolve2/open-math-agents.git'
formal_remote='https://github.com/google-deepmind/formal-conjectures.git'
run_root=$(mktemp -d /workspaces/erdos13-check.XXXXXX)
path="proofs/$target.lean"
exec > >(tee "$run_root/session.log") 2>&1
printf 'Verification workspace %s\n' "$run_root"
df -h "$run_root"
test "$(git -C "$worker_repo" branch --show-current)" = "$branch"
test -z "$(git -C "$worker_repo" status --porcelain)"
git -C "$worker_repo" show "$candidate:$worker/lean/$target.lean" > "$run_root/candidate.lean"
echo "$digest  $run_root/candidate.lean" | sha256sum -c -
if ! command -v elan >/dev/null && ! test -x "$HOME/.elan/bin/elan"; then
  curl -fsSL --retry 3 https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$run_root/elan-init.sh"
  sh "$run_root/elan-init.sh" -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
export GIT_TERMINAL_PROMPT=0

archive_receipt() {
  local src=$1 tag=$2 base=$3 status=$4 folder
  folder="$worker/runs/isolated-native/$tag-$base"
  git -C "$worker_repo" pull --ff-only origin "$branch"
  mkdir -p "$worker_repo/$folder"
  cp -a "$src/." "$worker_repo/$folder/"
  git -C "$worker_repo" add -- "$folder"
  if ! git -C "$worker_repo" diff --cached --quiet; then
    git -C "$worker_repo" -c user.name='Proof verification' -c user.email='noreply@localhost' \
      commit -m "Erdos13 upper-half H1: preserve native $tag check, exit $status, zero source sorries"
    git -C "$worker_repo" push origin "HEAD:refs/heads/$branch"
  fi
}

run_check() {
  local tag=$1 base=$2 checker runtime result fc template rc
  checker="$run_root/upstream-$tag"
  runtime="$run_root/formal-$tag"
  result="$run_root/results-$tag"
  mkdir -p "$result"
  git init -q "$checker"
  git -C "$checker" remote add origin "$canonical"
  git -C "$checker" fetch --depth=1 --no-tags --filter=blob:none origin "$base"
  git -C "$checker" sparse-checkout init --no-cone
  printf '/tools/\n/data/\n/reductions/Erdos13.erdos_13.variants.general.R2.lean\n/reductions/Erdos13.erdos_13.variants.general.R2.H4.R1.lean\n' |
    git -C "$checker" sparse-checkout set --no-cone --stdin
  git -C "$checker" switch -c "verify-$tag" FETCH_HEAD
  git -C "$checker" rev-parse HEAD > "$result/checker-head.txt"
  test "$(cat "$result/checker-head.txt")" = "$base"
  test -z "$(git -C "$checker" ls-tree HEAD -- "$path")"
  mkdir -p "$checker/proofs" "$checker/statements"
  cp "$run_root/candidate.lean" "$checker/$path"
  git -C "$checker" add --sparse -- "$path"
  test "$(git -C "$checker" diff --cached --name-only)" = "$path"
  git -C "$checker" -c user.name='Proof verification' -c user.email='noreply@localhost' commit -qm "Verify $target"
  git -C "$checker" rev-parse HEAD > "$result/submission-head.txt"
  git -C "$checker" diff --name-only "$base" HEAD > "$result/submission-files.txt"
  test -z "$(git -C "$checker" status --porcelain)"
  (cd "$checker" && python3 -I tools/lint.py "$path" data/catalog.json) | tee "$result/lint.json"
  fc=$(jq -er '.meta.upstreamCommit | select(test("^[0-9a-f]{40}$"))' "$checker/data/catalog.json")
  template="$run_root/template-$fc"
  if ! test -d "$template"; then
    git init -q "$template"
    git -C "$template" fetch --depth=1 --no-tags "$formal_remote" "$fc"
    git -C "$template" checkout -q --detach FETCH_HEAD
    (cd "$template" && elan toolchain install "$(cat lean-toolchain)" && lean --version && lake exe cache get)
    # The disposable environment need only keep the installed library files.
    rm -rf "$HOME/.cache/mathlib"
  fi
  git -C "$template" worktree add --detach "$runtime" "$fc"
  mkdir -p "$runtime/.lake"
  ln -s "$template/.lake/packages" "$runtime/.lake/packages"
  git -C "$runtime" rev-parse HEAD > "$result/formal-head.txt"
  (cd "$runtime" && lean --version) | tee "$result/lean-version.txt"
  cp "$runtime/lean-toolchain" "$result/lean-toolchain.txt"
  (cd "$checker" && sha256sum "$path") > "$result/sha256.txt"
  (cd "$checker" && sha256sum tools/check.sh tools/lint.py data/catalog.json) > "$result/verifier-sha256.txt"
  printf 'OMA_FC=%s OMA_CHECK_GIT_SOURCE=1 bash tools/check.sh %s %s\n' "$runtime" "$path" "$result/verdict.json" > "$result/command.txt"
  (cd "$checker"
   set +e
   env -i HOME="$HOME" PATH="$PATH" CI=true OMA_FC="$runtime" OMA_CHECK_GIT_SOURCE=1 \
     bash tools/check.sh "$path" "$result/verdict.json"
   printf '%s\n' "$?" > "$result/exit-status.txt"
  ) 2>&1 | tee "$result/stdout.log"
  rc=$(cat "$result/exit-status.txt")
  if test -f "$result/verdict.json"; then cat "$result/verdict.json"; fi
  archive_receipt "$result" "$tag" "$base" "$rc"
  test "$rc" = 0
  jq -e --arg t "$target" '.ok == true and .verdict == "accepted" and .problem == $t and .theorem == "OMA.solution"' "$result/verdict.json" >/dev/null
}

run_check first "$first_base"
latest=$(git ls-remote "$canonical" refs/heads/main | cut -f1)
[[ "$latest" =~ ^[a-f0-9]{40}$ ]]
run_check clean "$latest"
echo "Both canonical checks accepted."
