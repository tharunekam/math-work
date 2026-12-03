#!/usr/bin/env bash
set -euo pipefail
root=/workspace/scratch/e63cbe13d461/euclidean-midpoint-rigidity/pinned-build
runtime=/workspace/scratch/993f2fea07fd/lean-env
lock=/workspace/scratch/993f2fea07fd/fleet/research/math-fleet/tools/runtime_lock.sh
exec bash "$lock" shared "$runtime" -- bash -c '
  set -euo pipefail
  . "$1/env.sh"
  cd "$1/fc"
  compiled=( "$OMA_FC"/.lake/packages/*/.lake/build/lib/lean )
  export LEAN_PATH=$(IFS=:; printf "%s" "$2:${compiled[*]}:$OMA_FC/.lake/build/lib/lean")
  cd "$2"
  shift 2
  exec lean -j 1 "$@"
' bash "$runtime" "$root" "$@"
