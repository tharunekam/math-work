#!/usr/bin/env bash
set -euo pipefail
root=/workspace/scratch/e63cbe13d461
rt=/workspace/scratch/993f2fea07fd/lean-env
source "$rt/env.sh"
work="$root/publisher-audit/moment-integrability-check"
prev="$root/publisher-audit/lean-check"
mkdir -p "$work"
cp "$root/wastlund-zero-free/lean/MomentIntegrability.lean" "$work/"
cd "$OMA_FC"
lake env bash -s -- "$work" "$prev" <<'INNER'
set -euo pipefail
LEAN_PATH=$(python -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)))')
cd "$1"
export LEAN_PATH="$PWD:$2:$LEAN_PATH"
lean --version
sha256sum MomentIntegrability.lean "$2"/CostBounds.lean "$2"/OMAStatements/S_arxiv_2602_07563.lean
lean -o MomentIntegrability.olean MomentIntegrability.lean
cat > MomentAudit.lean <<'AUDIT'
import MomentIntegrability
#print axioms Wastlund.MomentIntegrability.integrableOn_momentGF_integrand
#print axioms Wastlund.MomentIntegrability.analyticOnNhd_momentGF
#print axioms Wastlund.MomentIntegrability.continuousOn_momentGF
AUDIT
lean MomentAudit.lean
INNER
