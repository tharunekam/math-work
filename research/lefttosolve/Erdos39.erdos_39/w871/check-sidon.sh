#!/usr/bin/env bash
set -euo pipefail
: "${GITHUB_WORKSPACE:?Set GITHUB_WORKSPACE to the directory holding the research and formal checkouts}"
receipts="$GITHUB_WORKSPACE/receipts"
src="$GITHUB_WORKSPACE/research/research/lefttosolve/Erdos39.erdos_39/w871"
cd "$GITHUB_WORKSPACE/formal"
mkdir -p "$receipts"
exec > >(tee "$receipts/check.log") 2>&1
trap 'echo "$?" > "$receipts/exit-status.txt"' EXIT
git -C "$GITHUB_WORKSPACE/research" rev-parse HEAD
git rev-parse HEAD
git -C .lake/packages/mathlib rev-parse HEAD
lean --version
python3 "$src/check_core.py" "$(git -C "$GITHUB_WORKSPACE/research" rev-parse HEAD)" \
  --repo "$GITHUB_WORKSPACE/research" --lean "$(lean --print-prefix)/bin/lean" > "$receipts/core-kernel.json"
python3 "$src/lifted_horizon.py" > "$receipts/lifted-124.txt"
# Keep helper modules away from the source tree: the source-tree prefix
# shadows compiled FormalConjecturesForMathlib objects in the lake environment.
helper_dir="$(mktemp -d "$PWD/.w871-lean.XXXXXX")"
cd "$helper_dir"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
failed=0
modules=(DifferenceAvoidance SeparatedUnion GreedyExtension WindowPacking PrimeBlocks HalfPrimeBlocks RulerBlocks SeedBlocks BandNumbers Finite113 RankTransfer FiniteCodec CodedFinite113 CodecLowerBound CyclicWindow)
for module in "${modules[@]}"; do
  cp "$src/$module.lean" "$module.lean"
  sha256sum "$module.lean" >> "$receipts/sources.sha256"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' "$module.lean"; then
    exit 1
  fi
  echo "lean -DwarningAsError=true -o $module.olean $module.lean"
  if lean -DwarningAsError=true -o "$module.olean" "$module.lean"; then
    echo "$module 0" >> "$receipts/module-status.txt"
  else
    code=$?
    echo "$module $code" >> "$receipts/module-status.txt"
    failed=1
  fi
done
if ((failed)); then exit 1; fi
cat > W871Axioms.lean <<'LEAN'
import DifferenceAvoidance
import SeparatedUnion
import GreedyExtension
import WindowPacking
import Finite113
import RankTransfer
import CodedFinite113
import CodecLowerBound
import HalfPrimeBlocks
import CyclicWindow
#print axioms Erdos39.avoid_finite_differences
#print axioms Erdos39.isSidon_separated_union
#print axioms Erdos39.greedy_extension_card
#print axioms SidonWindow.eightImpossible
#print axioms Erdos39.Finite113.finite_polynomial_envelope
#print axioms Erdos39.RankTransfer.transfer_of_countThrough
#print axioms Erdos39.FiniteCodec.decode_signed
#print axioms Erdos39.CodedFinite113.witness_isSidon
#print axioms Erdos39.CodedFinite113.witness_scale_count
#print axioms Erdos39.CodecLowerBound.integer_envelope_lower_bound
#print axioms SidonHalfPrimeBlocks.positiveDifference
#print axioms Erdos39.CyclicWindow.exists_cyclic_arc
LEAN
echo 'lean -DwarningAsError=true W871Axioms.lean'
lean -DwarningAsError=true W871Axioms.lean | tee "$receipts/axioms.txt"
python3 - "$receipts/axioms.txt" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
targets = (
    "Erdos39.avoid_finite_differences", "Erdos39.isSidon_separated_union",
    "Erdos39.greedy_extension_card", "SidonWindow.eightImpossible",
    "Erdos39.Finite113.finite_polynomial_envelope",
    "Erdos39.RankTransfer.transfer_of_countThrough",
    "Erdos39.FiniteCodec.decode_signed", "Erdos39.CodedFinite113.witness_isSidon",
    "Erdos39.CodedFinite113.witness_scale_count",
    "Erdos39.CodecLowerBound.integer_envelope_lower_bound", "SidonHalfPrimeBlocks.positiveDifference",
    "Erdos39.CyclicWindow.exists_cyclic_arc",
)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for target in targets:
    match = re.search(r"'" + re.escape(target) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
    if match:
        used = {a.strip() for a in match.group(1).split(",") if a.strip()}
        if used <= allowed:
            continue
    if f"'{target}' does not depend on any axioms" not in text:
        raise SystemExit(f"Unexpected axiom report for {target}")
PY
