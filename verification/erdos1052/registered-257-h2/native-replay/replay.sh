#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${OMA_PINNED_FC:?set OMA_PINNED_FC to the built formal-conjectures checkout}"
packages=("$OMA_PINNED_FC"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH="$PWD:$OMA_PINNED_FC/.lake/build/lib/lean"
for package in "${packages[@]}"; do
  LEAN_PATH+=":$package"
done
for module in L18Imports FormalConjectures/ErdosProblems/1052 OMAReductions/R_Erdos1052_erdos_1052_R1 OMAReductions/R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 FastDiag; do
  lean -j1 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
leanchecker -v FastDiag
