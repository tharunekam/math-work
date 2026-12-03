#!/usr/bin/env bash
set -euo pipefail
official=$(cd "$(dirname "$0")" && pwd)
runtime=/workspace/scratch/9b970b7031c0/lean-runtime
lock=/workspace/scratch/5e79e4361529/fleet-math-work/research/math-fleet/tools/runtime_lock.sh
if [[ ${1:-} != --holding-exclusive-lock ]]; then
  exec bash "$lock" exclusive "$runtime" -- bash "$0" --holding-exclusive-lock
fi
cd "$official/candidate"
export PATH="$runtime/toolchain/bin:$PATH"
export OMA_FC="$runtime/formal"
unset OMA_CHECK_GIT_SOURCE
export MATHLIB_NO_CACHE_ON_UPDATE=1 MATHLIB_CACHE_DIR="$runtime/download/mathlib"
export LEAN_NUM_THREADS=1 GIT_NO_LAZY_FETCH=1
target=proofs/arxiv-1810.06660.R2.H1.R1.H2.R2.H1.lean
date -u --iso-8601=ns > "$official/start-utc.txt"
python "$runtime/cache_guard.py"
bwrap --ro-bind / / --dev-bind /dev /dev --proc /proc --tmpfs /tmp --bind "$runtime" "$runtime" --ro-bind "$runtime/cache-view" "$runtime/cache-view" --bind "$official" "$official" --ro-bind "$official/candidate" "$official/candidate" bash tools/check.sh "$target" "$official/verdict.json" > "$official/check.stdout" 2> "$official/check.stderr" && status=0 || status=$?
printf '%s\n' "$status" > "$official/check.exit"
date -u --iso-8601=ns > "$official/end-utc.txt"
python "$runtime/cache_guard.py"
exit "$status"
