#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
base=/workspace/scratch/e63cbe13d461/scout-research/arxiv-2402.00648/statement.lean
sed '/^theorem main :/,$d' "$base" > CoordinateCheck.lean
cat Declarations.lean.inc >> CoordinateCheck.lean
echo 'end OMA.S_arxiv_2402_00648' >> CoordinateCheck.lean
runtime=/workspace/scratch/993f2fea07fd/lean-env
. "$runtime/env.sh"
all_lean=( "$OMA_FC"/.lake/packages/*/.lake/build/lib/lean )
export LEAN_PATH=$(IFS=:; echo "${all_lean[*]}:$OMA_FC/.lake/build/lib/lean")
bash /workspace/scratch/993f2fea07fd/fleet/research/math-fleet/tools/runtime_lock.sh shared "$runtime" -- lean CoordinateCheck.lean
