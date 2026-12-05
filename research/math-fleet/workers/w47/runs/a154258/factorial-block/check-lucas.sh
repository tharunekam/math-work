#!/usr/bin/env bash
set -euo pipefail
packet=$1
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
python "$packet/fast/emit-checks.py" "$packet/64-32.json" "$out"
python "$packet/pack-lucas-native.py" "$packet/64-32.json" "$out"
python "$packet/fast/pack-fast.py" "$out/LucasCombined.lean" "$out/FastCombined.lean"
cmp "$out/FastAll.lean" "$packet/fast/FastAll.lean"
cmp "$out/FastCombined.lean" "$packet/fast/FastCombined.lean"
cp "$packet/LucasCheck.lean" "$packet/fast/FastPower.lean" "$out"
for name in LucasCheck FastPower FastAll FastCombined; do
  path="$out/$name.lean"
  printf '\nmodule=%s git_blob=%s\n' "$name" "$(git hash-object "$path")"
  if grep -Ew 'sorry|admit|axiom|native_decide' "$path"; then exit 1; fi
  lean --root="$out" -j1 -DautoImplicit=false -o "$out/$name.olean" "$path" 2>&1 | tee "$out/$name.log"
  test -s "$out/$name.olean"
  if grep -E 'sorryAx|error:|warning:' "$out/$name.log"; then exit 1; fi
done
