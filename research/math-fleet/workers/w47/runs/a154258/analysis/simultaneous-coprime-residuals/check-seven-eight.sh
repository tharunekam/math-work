#!/usr/bin/env bash
set -euo pipefail

catalog=$1
five=$2
build=$(mktemp -d)
cp "$five/FiveCensus.lean" "$five/FiveFinite.lean" "$build/"
for unit in CoreResidueCover ResidueCoverKernel ResidualFactorKernel ResidualCatalog CheckedRanges DirectCoprimeRows SevenEightObstructions SevenEightCoprime AvoidSevenDivisors; do
  cp "$catalog/$unit.lean" "$build/"
done
python3 -I "$catalog/generate-residue-instances.py" "$catalog/descending-residue-trees.json" "$build"
python3 -I "$catalog/generate-small-coprime.py" "$build"
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean --version
for unit in CoreResidueCover CheckedRanges Catalog7Parity1Graph Catalog7Parity0Graph Catalog8Parity1Graph Catalog8Parity0Graph ResidueCoverKernel ResidualFactorKernel FiveCensus FiveFinite ResidualCatalog DirectCoprimeRows SevenEightObstructions Catalog7Parity0 Catalog7Parity1 Catalog8Parity0 Catalog8Parity1 Small7 Small8 SevenEightCoprime AvoidSevenDivisors; do
  sha256sum "$unit.lean"
  log="$unit.log"
  printf 'lean -j1 -DautoImplicit=false --root=. -o %s.olean %s.lean\n' "$unit" "$unit"
  lean -j1 -DautoImplicit=false --root=. -o "$unit.olean" "$unit.lean" 2>&1 | tee "$log"
  test -s "$unit.olean"
  if grep -En '(warning|error)(\([^)]*\))?:|sorryAx' "$log"; then
    exit 1
  fi
  echo "accepted $unit"
done
