#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
checkout=$(cd -- "${1:?Supply the pinned FormalConjectures checkout}" && pwd)
test "$(git -C "$checkout" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
cd "$checkout"
lake exe cache get
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
for module in MaximumBasis OddSupports LabelExchange CentralForms ConeSection; do
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -R "$2" -o "$1/$3.olean" "$2/$3.lean"' bash "$out" "$src" "$module"
done
