#!/usr/bin/env bash
# Run once with a pinned FormalConjectures checkout and Lean installed via elan.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")" && pwd)
checkout=$(cd -- "${1:?Supply the path to a clean formal-conjectures checkout}" && pwd)
expected=9097e2f90e66d2f6244209cb1c07f7120d17ec53
actual=$(git -C "$checkout" rev-parse HEAD)
if [[ "$actual" != "$expected" ]]; then
  echo "Expected FormalConjectures $expected, found $actual" >&2
  exit 1
fi
cd "$checkout"
lake exe cache get
lake build 'FormalConjectures.ErdosProblems.«963»'
# Lake may emit package paths relative to the checkout. Keep this working directory.
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
for module in Witness RealWitness Case24 DirectFloor RealBridge; do
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -R "$2" -o "$1/$3.olean" "$2/$3.lean"' bash "$out" "$root" "$module"
done
