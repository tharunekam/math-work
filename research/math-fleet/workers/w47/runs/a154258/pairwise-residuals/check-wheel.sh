#!/usr/bin/env bash
set -euo pipefail
packet=$1
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
cp "$packet/Pairwise.lean" "$packet/WheelTransfer.lean" "$out"
for k in 5 6; do
  python "$packet/emit-wheel.py" "$packet/min$k.json" "$packet/small$k.json" "$out"
done
for path in "$out"/Pairwise.lean "$out"/WheelTransfer.lean "$out"/Wheel5Data.lean "$out"/Wheel5Part*.lean "$out"/Wheel5Exact.lean "$out"/Wheel6Data.lean "$out"/Wheel6Part*.lean "$out"/Wheel6Exact.lean; do
  name=$(basename "$path" .lean)
  printf '\nmodule=%s git_blob=%s\n' "$name" "$(git hash-object "$path")"
  if grep -Ew 'sorry|admit|axiom|native_decide' "$path"; then exit 1; fi
  lean --root="$out" -j1 -DautoImplicit=false -o "$out/$name.olean" "$path" 2>&1 | tee "$out/$name.log"
  test -s "$out/$name.olean"
  if grep -E 'sorryAx|error:|warning:' "$out/$name.log"; then exit 1; fi
done
