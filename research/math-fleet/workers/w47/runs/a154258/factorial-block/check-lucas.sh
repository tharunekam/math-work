#!/usr/bin/env bash
set -euo pipefail
packet=$1
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
python "$packet/emit-lucas.py" "$packet/64-32.json" "$out"
cp "$packet/LucasCheck.lean" "$out"
for path in "$out"/LucasCheck.lean "$out"/LucasLeaves.lean "$out"/LucasGroup*.lean "$out"/HardBlock.lean; do
  name=$(basename "$path" .lean)
  printf '\nmodule=%s git_blob=%s\n' "$name" "$(git hash-object "$path")"
  if grep -Ew 'sorry|admit|axiom|native_decide' "$path"; then exit 1; fi
  lean --root="$out" -j1 -DautoImplicit=false -o "$out/$name.olean" "$path" 2>&1 | tee "$out/$name.log"
  test -s "$out/$name.olean"
  if grep -E 'sorryAx|error:|warning:' "$out/$name.log"; then exit 1; fi
done
