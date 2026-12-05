#!/usr/bin/env bash
set -euo pipefail
proof_root=$1
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
cp "$proof_root/odd-index-gaps/ShiftRecurrence.lean" "$build_dir/"
for module in CollisionFacts CollisionClassification CollisionBoundary CollisionParity CollisionMultiplicity NatFibCollision; do
  cp "$proof_root/shift-collisions/formal/$module.lean" "$build_dir/"
done
cd "$build_dir"
export LEAN_PATH="$build_dir:${LEAN_PATH:-}"
lean --version
for module in ShiftRecurrence CollisionFacts CollisionClassification CollisionBoundary CollisionParity CollisionMultiplicity NatFibCollision; do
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
