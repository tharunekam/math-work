#!/usr/bin/env bash
# Runs on the isolated Actions runner, under the workflow's exclusive lock.
set -euo pipefail

submission=${1:?expected absolute submission directory}
results=${2:?expected absolute results directory}
manifest="$submission/manifest.json"
base=43f90123af851fab6e27c0ac3475d2caaae1dcb5
tools_tree=98cff74031cbf5a9160a1ba56e895b172bada735
fc=9097e2f90e66d2f6244209cb1c07f7120d17ec53
mathlib=0df444a360eaa60ab8c11dca51a86af692955474
checker_hash=28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf
lint_hash=177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f
stmt=statements/mo-485909.lean
proof=proofs/mo-485909.lean
runtime_root="$RUNNER_TEMP/w06-runtime"
checker="$RUNNER_TEMP/mo-485909-canonical"
export OMA_FC="$runtime_root/formal"
export OMA_CHECK_GIT_SOURCE=1

cp "$manifest" "$submission/git/statement.commit" "$submission/git/proof.commit" "$results/"
field() { jq -er --arg key "$1" '.[$key] | select(type == "string")' "$manifest"; }
test "$(field target)" = mo-485909
test "$(field base)" = "$base"
test "$(field tools_tree)" = "$tools_tree"
test "$(field formal_conjectures)" = "$fc"
test "$(field mathlib)" = "$mathlib"
test "$(field lean)" = 4.33.1
test "$(field checker_sha256)" = "$checker_hash"
test "$(field lint_sha256)" = "$lint_hash"
for kind in statement proof; do
  [[ $(field "${kind}_head") =~ ^[0-9a-f]{40}$ ]]
  [[ $(field "${kind}_tree") =~ ^[0-9a-f]{40}$ ]]
  [[ $(field "${kind}_sha256") =~ ^[0-9a-f]{64}$ ]]
done
printf '%s  %s\n' "$(field statement_sha256)" "$stmt" "$(field proof_sha256)" "$proof" > "$results/source-sha256.txt"
printf '%s  %s\n' "$checker_hash" tools/check.sh "$lint_hash" tools/lint.py > "$results/harness-sha256.txt"
(cd "$submission" && sha256sum --strict --check "$results/source-sha256.txt")

git init -q "$checker"
git -C "$checker" remote add origin https://github.com/lefttosolve2/open-math-agents.git
git -C "$checker" fetch -q --depth=1 --filter=blob:none origin "$base"
git -C "$checker" sparse-checkout set --no-cone -- /tools/ /data/ "/$stmt" "/$proof"
git -C "$checker" checkout -q --detach FETCH_HEAD
cd "$checker"
test "$(git rev-parse HEAD)" = "$base"
test "$(git rev-parse HEAD:tools)" = "$tools_tree"
data_tree=$(git rev-parse HEAD:data)
sha256sum --strict --check "$results/harness-sha256.txt"
test "$(jq -er '.meta.upstreamCommit' data/catalog.json)" = "$fc"

# Recreate each Git tree from the parent plus exactly one ordinary file, then
# hash the archived raw commit and verify its complete parent list and tree.
restore_commit() {
  local kind=$1 rel=$2 parent=$3 oid tree
  oid=$(field "${kind}_head")
  tree=$(field "${kind}_tree")
  test "$(git rev-parse HEAD)" = "$parent"
  install -D -m 0644 "$submission/$rel" "$rel"
  git add --sparse -- "$rel"
  test "$(git write-tree --missing-ok)" = "$tree"
  test "$(git hash-object -t commit -w "$submission/git/$kind.commit")" = "$oid"
  test "$(git rev-parse "$oid^{tree}")" = "$tree"
  test "$(git rev-list -1 --parents "$oid")" = "$oid $parent"
  test "$(git diff-tree --no-renames --no-commit-id --name-status -r "$parent" "$oid")" = "$(printf 'A\t%s' "$rel")"
  git reset --soft "$oid"
  test "$(git rev-parse HEAD:tools)" = "$tools_tree"
  test "$(git rev-parse HEAD:data)" = "$data_tree"
  git diff --quiet HEAD -- "$rel" tools/ data/
  printf '%s commit=%s parent=%s tree=%s file=%s\n' "$kind" "$oid" "$parent" "$tree" "$rel"
}

restore_commit statement "$stmt" "$base"
stmt_head=$(git rev-parse HEAD)
restore_commit proof "$proof" "$stmt_head"
proof_head=$(git rev-parse HEAD)
git diff-tree --no-renames --no-commit-id --name-status -r "$base" "$proof_head" > "$results/changed-paths.txt"
diff -u <(printf 'A\t%s\n' "$proof" "$stmt") "$results/changed-paths.txt"
sha256sum --strict --check "$results/source-sha256.txt"
printf '%s\n' "workflow_sha=$GITHUB_SHA" "run_id=$GITHUB_RUN_ID" "attempt=$GITHUB_RUN_ATTEMPT" \
  "base=$base" "tools_tree=$tools_tree" "data_tree=$data_tree" "statement=$stmt_head" "proof=$proof_head" \
  "formal_conjectures=$fc" "mathlib=$mathlib" "cache_hit=${CACHE_HIT:-false}" | tee "$results/pins.txt"

mkdir -p "$runtime_root"
export PATH="$runtime_root/lean-4.33.1-linux/bin:$PATH"
if [[ ${CACHE_HIT:-} != true ]]; then
  cd "$runtime_root"
  archive=lean-4.33.1-linux.tar.zst
  curl --fail --location --retry 3 -o "$archive" "https://github.com/leanprover/lean4/releases/download/v4.33.1/$archive"
  printf '%s  %s\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 "$archive" | sha256sum --strict --check
  tar --zstd -xf "$archive"
  rm "$archive"
  git init -q "$OMA_FC"
  git -C "$OMA_FC" remote add origin https://github.com/google-deepmind/formal-conjectures.git
  git -C "$OMA_FC" fetch -q --depth=1 origin "$fc"
  git -C "$OMA_FC" checkout -q --detach FETCH_HEAD
fi
test -x "$runtime_root/lean-4.33.1-linux/bin/lean"
test "$(git -C "$OMA_FC" rev-parse HEAD)" = "$fc"
test "$(cat "$OMA_FC/lean-toolchain")" = leanprover/lean4:v4.33.1
test "$(jq -er '.packages[] | select(.name == "mathlib") | .rev' "$OMA_FC/lake-manifest.json")" = "$mathlib"
test "$(git -C "$OMA_FC/.lake/packages/mathlib" rev-parse HEAD)" = "$mathlib"
lean --version | tee "$results/lean-version.txt"

# The cached research runtime may predate an added Mathlib import. Hydrate the
# exact submitted import closure before invoking the unchanged official checker.
cd "$OMA_FC"
mapfile -t modules < <(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' \
  "$submission/$stmt" "$submission/$proof" | sort -u)
(( ${#modules[@]} > 0 ))
lake exe cache get "${modules[@]}"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$mathlib"

cd "$checker"
overall=0
check_one() {
  local kind=$1 rel=$2 head=$3 lint_rc=0 check_rc=0
  git checkout -q --detach "$head"
  test "$(git rev-parse HEAD)" = "$head"
  test "$(git rev-parse HEAD:tools)" = "$tools_tree"
  test "$(git rev-parse HEAD:data)" = "$data_tree"
  git diff --exit-code HEAD -- "$rel" tools/ data/
  sha256sum --strict --check "$results/harness-sha256.txt"
  printf '%s  %s\n' "$(field "${kind}_sha256")" "$rel" | sha256sum --strict --check
  printf 'Checking %s at %s\n' "$rel" "$head"
  python3 -I tools/lint.py "$rel" data/catalog.json > "$results/$kind-lint.json" || lint_rc=$?
  cat "$results/$kind-lint.json"
  bash tools/check.sh "$rel" "$results/$kind-verdict.json" || check_rc=$?
  printf '%s lint_exit=%s check_exit=%s\n' "$kind" "$lint_rc" "$check_rc" | tee -a "$results/exit-codes.txt"
  if [[ -f "$results/$kind-verdict.json" ]]; then
    cat "$results/$kind-verdict.json"
  fi
  if (( lint_rc != 0 || check_rc != 0 )) ||
     ! jq -e '.ok == true' "$results/$kind-lint.json" > /dev/null ||
     ! jq -e '.verdict == "accepted"' "$results/$kind-verdict.json" > /dev/null; then
    overall=1
    return 0
  fi
  printf 'ACCEPTED %s at %s\n' "$rel" "$head"
}
check_one statement "$stmt" "$stmt_head"
check_one proof "$proof" "$proof_head"
exit "$overall"
