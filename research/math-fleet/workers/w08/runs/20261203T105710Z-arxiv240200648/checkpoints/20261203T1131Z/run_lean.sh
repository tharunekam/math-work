#!/usr/bin/env bash
set -euo pipefail
task_root=/workspace/scratch/e63cbe13d461/mobius-alignment
runtime_root=/workspace/scratch/993f2fea07fd/lean-env
lock_script=/workspace/scratch/993f2fea07fd/fleet/research/math-fleet/tools/runtime_lock.sh
exec bash "$lock_script" shared "$runtime_root" -- bash -c '
  set -euo pipefail
  . "$1/env.sh"
  cd "$1/fc"
  compiled_libraries=( "$OMA_FC"/.lake/packages/*/.lake/build/lib/lean )
  export LEAN_PATH=$(IFS=:; printf "%s" "$2:${compiled_libraries[*]}:$OMA_FC/.lake/build/lib/lean")
  lean_project_root="$2"
  shift 2
  exec lean -j "${MOBIUS_LEAN_THREADS:-1}" --root="$lean_project_root" "$@"
' bash "$runtime_root" "$task_root" "$@"
