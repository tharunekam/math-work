#!/usr/bin/env bash
set -euo pipefail
src="$1"
out="$RUNNER_TEMP/five-kernel"
mkdir -p "$out"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
printf 'source=%s\n' "$(git -C "$src" rev-parse HEAD)"
lean --version
for module in FiveCensus FiveFinite FiveSeparation FiveOffsets FivePacking FiveGlobal LargestWitnessRuns; do
  input="$src/$module.lean"
  blob="$(git -C "$src" hash-object "$input")"
  printf 'module=%s blob=%s\n' "$module" "$blob"
  if rg -n '\b(sorry|admit|axiom|native_decide)\b' "$input"; then exit 1; fi
  echo "lean -j1 -DautoImplicit=false --root=$src -o $out/$module.olean $input"
  lean -j1 -DautoImplicit=false "--root=$src" -o "$out/$module.olean" "$input" 2>&1 | tee "$out/$module.log"
  test -s "$out/$module.olean"
  if rg -n '(error|warning)(\([^)]*\))?:|sorryAx' "$out/$module.log"; then exit 1; fi
  echo "module_exit=$module:0"
done
