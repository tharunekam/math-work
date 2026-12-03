#!/usr/bin/env bash
set -euo pipefail
base=/workspace/scratch/e63cbe13d461
runtime=/workspace/scratch/993f2fea07fd/lean-env
source "$runtime/env.sh"
check_dir="$base/publisher-audit/lean-check"
mkdir -p "$check_dir/OMAStatements"
cp "$base/wastlund-zero-free/statement.lean" "$check_dir/OMAStatements/S_arxiv_2602_07563.lean"
cp "$base/wastlund-zero-free/lean/CostBounds.lean" "$check_dir/CostBounds.lean"
cd "$OMA_FC"
lake env bash -s -- "$check_dir" <<'INNER'
set -euo pipefail
LEAN_PATH=$(python -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)))')
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --version
sha256sum OMAStatements/S_arxiv_2602_07563.lean CostBounds.lean
lean -o OMAStatements/S_arxiv_2602_07563.olean OMAStatements/S_arxiv_2602_07563.lean
lean -o CostBounds.olean CostBounds.lean
cat > Audit.lean <<'AUDIT'
import CostBounds
#print axioms Wastlund.CostBounds.continuous_minCost
#print axioms Wastlund.CostBounds.minCost_nonneg
#print axioms Wastlund.CostBounds.minCost_le_matching
#print axioms Wastlund.CostBounds.minCost_zero
#print axioms Wastlund.CostBounds.minCost_le_average
#print axioms Wastlund.CostBounds.minCost_bounds
AUDIT
lean Audit.lean
INNER
