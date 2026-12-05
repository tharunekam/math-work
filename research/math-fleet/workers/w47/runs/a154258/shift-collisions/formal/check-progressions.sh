#!/usr/bin/env bash
set -euo pipefail
proof_root=$1
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
cd "$build_dir"
export LEAN_PATH="$build_dir:${LEAN_PATH:-}"
lean --version
sources=(fifty-shifts/FiftyBase square-progression/SquarePeriod shift-collisions/DuplicateProfiles
  shift-collisions/DuplicateScan shift-collisions/DuplicateScanAll shift-collisions/DuplicateEven
  shift-collisions/DuplicateOdd odd-index-gaps/ShiftRecurrence shift-collisions/formal/CollisionFacts
  shift-collisions/formal/CollisionClassification shift-collisions/formal/CollisionBoundary
  shift-collisions/formal/CollisionMultiplicity shift-collisions/formal/CollisionParity
  shift-collisions/formal/CollisionProgressions shift-collisions/SevenProfiles)
if [[ ${2:-core} = mathlib ]]; then
  sources+=(shift-collisions/formal/NatFibCollision shift-collisions/formal/NatFibProgressions
    shift-collisions/SevenUnique)
fi
for source in "${sources[@]}"; do
  module=${source##*/}
  cp "$proof_root/$source.lean" "$module.lean"
  echo "source_sha256=$(sha256sum "$module.lean")"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom)([^[:alnum:]_]|$)' "$module.lean"; then
    exit 1
  fi
  echo "lean -j1 -DautoImplicit=false -o $module.olean $module.lean"
  lean -j1 -DautoImplicit=false -o "$module.olean" "$module.lean" 2>&1 | tee "$module.log"
  if grep -Eq '(warning:|error:|sorryAx)' "$module.log"; then
    exit 1
  fi
done
echo checker_exit=0
