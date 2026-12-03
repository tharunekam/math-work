#!/usr/bin/env bash
# Run only after the public fork contains the complete proof at the given head.
# Usage: bash work/a187142-single/check-fork-head.sh BASE_SHA FORK_HEAD_SHA
set -euo pipefail
[[ $# == 2 && $1 =~ ^[0-9a-f]{40}$ && $2 =~ ^[0-9a-f]{40}$ ]] || {
  echo "Supply the canonical base SHA and the exact public fork head SHA." >&2
  exit 64
}
base=$1
head=$2
root=$(cd "$(dirname "$0")/../.." && pwd)
runtime="$root/lean-runtime"
submission=proofs/oeis-a187142.R1.H1.lean
digest=9adf7b52faac80e1b48948b401ae8c663f86d53e3e1b0db9078b1e3f8c773c3e
fork_url=https://github.com/tharunekam/open-math-agents.git
fc=9097e2f90e66d2f6244209cb1c07f7120d17ec53
mathlib=0df444a360eaa60ab8c11dca51a86af692955474

test "$(git -C "$runtime/formal-v2" rev-parse HEAD)" = "$fc"
test "$(git -C "$runtime/formal-v2/.lake/packages/mathlib" rev-parse HEAD)" = "$mathlib"
run=$(mktemp -d "$root/work/a187142-single/fork-check-$head.XXXXXXXX")
source_tree="$run/source"
echo "Fork check records: $run"
git init --quiet "$source_tree"
cd "$source_tree"
for objects in "$root/work/a187142-single/reconcile.git/objects" \
    "$runtime/checker/.git/objects" "$root/publication.git/objects" \
    "$root/work/w01-scout-20261203/13h54-fleet/evidence.git/objects"; do
  if [[ -d "$objects" ]]; then
    printf '%s\n' "$objects" >> .git/objects/info/alternates
  fi
done
git remote add origin "$fork_url"
git config remote.origin.promisor true
git config remote.origin.partialclonefilter blob:none
git config core.sparseCheckout true
git config core.sparseCheckoutCone false
git config core.autocrlf false
printf '%s\n' /tools/ /data/ /content/proposals/ /statements/oeis-a187142.lean \
  /reductions/oeis-a187142.R1.lean "/$submission" > .git/info/sparse-checkout
git -c protocol.version=2 fetch --no-tags --depth=2 --filter=blob:none origin "$head"
test "$(git rev-parse FETCH_HEAD)" = "$head"
git checkout --quiet --detach "$head"
git merge-base --is-ancestor "$base" "$head"
git diff --no-renames --name-status "$base" "$head" > "$run/changed-paths.txt"
test "$(cat "$run/changed-paths.txt")" = "$(printf 'A\t%s' "$submission")"
test "$(git rev-parse "HEAD:$submission")" = 00b446fc0e65399c8ab9ae11630b60a35da1c85f
printf '%s  %s\n' "$digest" "$submission" | sha256sum --check
test "$(wc -c < "$submission")" -eq 143373
python3 -I -c 'import json,sys; assert json.load(open("data/catalog.json"))["meta"]["upstreamCommit"] == sys.argv[1]' "$fc"

git ls-tree -r HEAD -- tools data content/proposals statements/oeis-a187142.lean \
  reductions/oeis-a187142.R1.lean "$submission" > "$run/input-blobs.txt"
printf '%s\n' "$fork_url" > "$run/source-repository.txt"
git rev-parse HEAD > "$run/fork-head.txt"
printf '%s\n' "$base" > "$run/base.txt"
printf '%s\n' "$fc" > "$run/formal-head.txt"
printf '%s\n' "$mathlib" > "$run/mathlib-head.txt"
"$runtime/toolchain/bin/lean" --version > "$run/lean-version.txt"
sha256sum "$submission" > "$run/proof-sha256.txt"
date -u +%FT%TZ > "$run/started.txt"

# run-v2 mounts the source tree read-only, masks /tmp, and grants the checker
# write access to our private FC project. It locks this runtime and validates
# the immutable Mathlib cache before and after. A fresh report path also
# prevents a previous run's verdict from surviving a failed check.
private_result=$(mktemp -d "$runtime/fork-check-result.XXXXXXXX")
set +e
GIT_NO_LAZY_FETCH=1 LEAN_NUM_THREADS=1 "$runtime/run-v2" \
  bash tools/check.sh "$submission" "$private_result/verdict.json" \
  > "$run/check.stdout" 2> "$run/check.stderr"
rc=$?
set -e
printf '%s\n' "$rc" > "$run/check-exit-code.txt"
date -u +%FT%TZ > "$run/finished.txt"
if [[ -f "$private_result/verdict.json" ]]; then
  cp "$private_result/verdict.json" "$run/verdict.json"
  cat "$run/verdict.json"
fi
if (( rc != 0 )); then
  cat "$run/check.stderr" >&2
  exit "$rc"
fi
python3 -I - "$run/verdict.json" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as source:
    verdict = json.load(source)
assert verdict["ok"] and verdict["verdict"] == "accepted", verdict
assert verdict["target"] == "OMA.R_oeis_a187142_R1.H1", verdict
assert verdict["file"] == "proofs/oeis-a187142.R1.H1.lean", verdict
PY
echo "Accepted on fork head $head. Exact execution records: $run"
