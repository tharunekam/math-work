#!/usr/bin/env bash
set -euo pipefail
src="$1"
out="$RUNNER_TEMP/five-kernel"
mkdir -p "$out"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
printf 'source=%s\n' "$(git -C "$src" rev-parse HEAD)"
lean --version
clean=0
for module in FiveCensus FiveFinite FourFinite FiveSeparation FiveOffsets FivePacking NearDifference PatternReduction FourLarge FourClassification FiveGlobal LargestWitnessRuns FourTwinPrimes FourPrimeFibers; do
  case "$module" in
    NearDifference) dir="$src/../../shift-difference" ;;
    PatternReduction) dir="$src/.." ;;
    *) dir="$src" ;;
  esac
  input="$dir/$module.lean"
  blob="$(git -C "$src" hash-object "$input")"
  printf 'module=%s blob=%s\n' "$module" "$blob"
  if rg -n '\b(sorry|admit|axiom|native_decide)\b' "$input"; then exit 1; fi
  echo "lean -j1 -DautoImplicit=false --root=$dir -o $out/$module.olean $input"
  lean -j1 -DautoImplicit=false "--root=$dir" -o "$out/$module.olean" "$input" 2>&1 | tee "$out/$module.log"
  test -s "$out/$module.olean"
  if rg -n '(error|warning)(\([^)]*\))?:|sorryAx' "$out/$module.log"; then clean=1; fi
  echo "module_exit=$module:0"
done
exit "$clean"
