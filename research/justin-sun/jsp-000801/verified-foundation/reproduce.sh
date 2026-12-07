#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
checkout=$(cd -- "${1:?Supply the pinned FormalConjectures checkout}" && pwd)
test "$(git -C "$checkout" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
cd "$checkout"
lake exe cache get
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -R "$2" -o "$1/MaximumBasis.olean" "$2/MaximumBasis.lean"' bash "$out" "$src"
