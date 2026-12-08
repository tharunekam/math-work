#!/usr/bin/env bash
set -euo pipefail
case "$(lean --version)" in
  *"version 4.33.1,"*"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"*) ;;
  *) echo "Expected the official Lean 4.33.1 compiler." >&2; exit 1 ;;
esac
src=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp "$src"/*.lean "$build/"
cd "$build"
export LEAN_PATH="$build"
for n in CertifiedLogRotation RotationPowerLadder RotationPowerCells RotationSectorCut RotationSectorBounds JointSectorBudget Prime41JointChargeCongruence Prime41JointChargeAttained Prime41JointBinaryAttained; do
  echo "Checking $n"
  lean -j1 -DElab.async=false -DwarningAsError=true --root=. -o "$n.olean" "$n.lean"
  leanchecker "$n"
done
