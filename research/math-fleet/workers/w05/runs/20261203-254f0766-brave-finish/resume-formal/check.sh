#!/usr/bin/env bash
set -eu
source_dir=$(cd "$(dirname "$0")" && pwd -P)
runtime_dir=$(cd "$source_dir/../../lean-runtime" && pwd -P)
exec 9</workspace/scratch/993f2fea07fd/lean-env/runtime.lock
flock --shared --timeout 600 --conflict-exit-code 75 9
timeout --signal=TERM --kill-after=10s 180s "$runtime_dir/run-lean-readonly" "$source_dir/PredecessorCeiling.lean"
