#!/usr/bin/env bash
set -euo pipefail

sources=$(realpath "$1")
out=$(realpath "$2")
lean_binary=$(elan which lean)
export LEAN_PATH="$out:${LEAN_PATH:-}"
cd "$out"
"$lean_binary" --version
for unit in CoreResidueCover CoreResidualArithmetic CoreCandidateCatalog CoreDirectCoprimeRows CorePigeon CoreSmallObstruction CoreDivisorAvoidance CoreFirstGapLower CoreFirstGap CoreFiniteDuality CoreFibBridge CoreAvoidanceMathlib CoreGap443Mathlib; do
  cp "$sources/$unit.lean" .
  sha256sum "$unit.lean"
  python3 "$sources/verify-one-pinned.py" "$out" "$unit" "$lean_binary"
done
python3 -I "$sources/first-packing-transversal-gap.py" "$out/regenerated-witnesses.json"
cmp "$sources/first-packing-transversal-gap.json" "$out/regenerated-witnesses.json"
python3 -I "$sources/generate-first-gap.py" "$out/regenerated-witnesses.json" "$out"
python3 -u "$sources/first-gap-native.py" "$out" "$lean_binary" "$sources/verify-one-pinned.py"
cp "$sources/FirstStrictGap.lean" .
python3 "$sources/verify-one-pinned.py" "$out" FirstStrictGap "$lean_binary"
