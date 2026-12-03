#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
task_root=/workspace/scratch/e63cbe13d461/mobius-alignment
base=/workspace/scratch/e63cbe13d461/scout-research/arxiv-2402.00648/statement.lean
cat > DevCoordinates.lean <<'LEAN'
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ByContra
LEAN
sed -n '/^namespace OMA/,/^theorem main :/{ /^theorem main :/!p; }' "$base" >> DevCoordinates.lean
cat Declarations.lean.inc >> DevCoordinates.lean
echo 'end OMA.S_arxiv_2402_00648' >> DevCoordinates.lean
bash "$task_root/run_lean.sh" "$PWD/DevCoordinates.lean"
