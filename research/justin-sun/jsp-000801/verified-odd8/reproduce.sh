#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
checkout=$(cd -- "${1:?Supply the pinned mathlib or FormalConjectures checkout}" && pwd)
cd "$checkout"
if [[ "$(git rev-parse HEAD)" != 9097e2f90e66d2f6244209cb1c07f7120d17ec53 && "$(git rev-parse HEAD)" != 0df444a360eaa60ab8c11dca51a86af692955474 ]]; then
  echo 'Unexpected checkout revision' >&2
  exit 1
fi
lake exe cache get
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
for module in Witness Sextuple RelationNormals OddSmallWitness Odd8Defs Odd8Five Odd8Tree{0..8} Odd8Tree OddEight; do
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -R "$2" -o "$1/$3.olean" "$2/$3.lean"' bash "$out" "$src" "$module"
done
