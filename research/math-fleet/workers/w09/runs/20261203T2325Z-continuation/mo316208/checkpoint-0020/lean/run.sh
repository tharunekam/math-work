#!/usr/bin/env bash
set -euo pipefail
src_dir=$(cd "$(dirname "$0")" && pwd)
runtime_dir=/workspace/scratch/993f2fea07fd/lean-env
runtime_lock=/workspace/scratch/993f2fea07fd/resume-20261203T2156Z/tools/runtime_lock.sh
source "$runtime_dir/env.sh"
cd "$OMA_FC"
exec bash "$runtime_lock" shared "$runtime_dir" -- lake env bash -c '
  cd "$1"
  export LEAN_PATH="$1/build:$LEAN_PATH"
  shift
  exec lean "$@"
' _ "$src_dir" "$@"
