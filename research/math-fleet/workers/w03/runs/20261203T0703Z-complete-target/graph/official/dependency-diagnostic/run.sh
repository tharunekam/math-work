#!/usr/bin/env bash
set -euo pipefail
diag=$(cd "$(dirname "$0")" && pwd)
runtime=/workspace/scratch/9b970b7031c0/lean-runtime
lock=/workspace/scratch/5e79e4361529/fleet-math-work/research/math-fleet/tools/runtime_lock.sh
if [[ ${1:-} != --locked ]]; then
  exec bash "$lock" exclusive "$runtime" -- bash "$0" --locked
fi
cd "$runtime/formal"
export PATH="$runtime/toolchain/bin:$PATH"
export OMA_FC="$runtime/formal" LEAN_NUM_THREADS=1
export MATHLIB_NO_CACHE_ON_UPDATE=1 MATHLIB_CACHE_DIR="$runtime/download/mathlib" GIT_NO_LAZY_FETCH=1
git hash-object OMAStatements/S_arxiv_1810_06660.lean > "$diag/staged-root.gitblob"
test "$(cat "$diag/staged-root.gitblob")" = 1b92d4290264cc21b07cf4c5379ff3ece46e3b91
python "$runtime/cache_guard.py"
bwrap --ro-bind / / --dev-bind /dev /dev --proc /proc --tmpfs /tmp --bind "$runtime" "$runtime" --ro-bind "$runtime/cache-view" "$runtime/cache-view" --bind "$diag" "$diag" python "$diag/watch.py" && status=0 || status=$?
python "$runtime/cache_guard.py"
exit "$status"
