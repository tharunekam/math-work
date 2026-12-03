#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
rt=/workspace/scratch/993f2fea07fd/lean-env
source "$rt/env.sh"
libraries=( "$OMA_FC"/.lake/packages/*/.lake/build/lib/lean )
export LEAN_PATH=$(IFS=:; echo "$PWD:${libraries[*]}:$OMA_FC/.lake/build/lib/lean")
exec bash /workspace/scratch/993f2fea07fd/fleet/research/math-fleet/tools/runtime_lock.sh shared "$rt" -- lean -j 1 "$@"
