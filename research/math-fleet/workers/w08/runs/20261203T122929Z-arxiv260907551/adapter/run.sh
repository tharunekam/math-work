#!/usr/bin/env bash
set -euo pipefail
adapter_dir=$(cd -- "$(dirname -- "$0")" && pwd)
runtime_dir=/workspace/scratch/993f2fea07fd/lean-env
lock_script=/workspace/scratch/993f2fea07fd/fleet/research/math-fleet/tools/runtime_lock.sh
exec bash "$lock_script" shared "$runtime_dir" -- bash -c '
  set -euo pipefail
  . "$1/env.sh"
  cd "$1/fc"
  packages=( "$OMA_FC"/.lake/packages/*/.lake/build/lib/lean )
  export LEAN_PATH=$(IFS=:; printf "%s" "$2:$2/../pinned-build:${packages[*]}:$OMA_FC/.lake/build/lib/lean")
  cd "$2"
  shift 2
  exec lean -j 1 "$@"
' bash "$runtime_dir" "$adapter_dir" "$@"
