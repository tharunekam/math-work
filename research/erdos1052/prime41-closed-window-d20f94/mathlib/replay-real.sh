#!/usr/bin/env bash
set -euo pipefail
mathlib=$(realpath "${1:?Pass the pinned Mathlib checkout}")
src=$(cd "$(dirname "$0")" && pwd)
test "$(git -C "$mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
libraries=$(cd "$mathlib" && lake env printenv LEAN_PATH)
absolute_paths=$(python3 -I - "$mathlib" "$libraries" <<'PY'
import os, sys
root, items = sys.argv[1:]
print(os.pathsep.join(os.path.abspath(os.path.join(root, p)) for p in items.split(os.pathsep) if p))
PY
)
export LEAN_PATH="$build:$absolute_paths"
cd "$build"
for name in CertifiedLogRotation Prime41LogEnclosuresPowers Prime41LogEnclosuresEndpoints Prime41LogEnclosuresIntegerRotation; do
  cp "$src/../$name.lean" .
  lean --root=. -j1 -DElab.async=false -DwarningAsError=true -o "$name.olean" "$name.lean"
  leanchecker "$name"
done
name=Prime41LogEnclosuresRealShift
cp "$src/$name.lean" .
lean --root=. -j1 -DElab.async=false -DwarningAsError=true -o "$name.olean" "$name.lean"
leanchecker "$name"
