#!/usr/bin/env bash
set -euo pipefail
packet=$1
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
for name in FiberBudget FibonacciBounds FiniteFibers ProductFamilies DyadicWitnesses FiniteAvoidance QuantitativeAvoidance BinomialBudget IntegralPrimeScale PrimeSupply ExactSunMultiplicity ExactSunAvoidance PrimeScale SunGrid SeparatedShifts UnboundedMultiplicity; do
  cp "$packet/$name.lean" "$out/"
  printf 'module=%s git_blob=%s\n' "$name" "$(git hash-object "$out/$name.lean")"
  if grep -Ew 'sorry|admit|axiom|native_decide' "$out/$name.lean"; then exit 1; fi
  lean --root="$out" -j1 -DautoImplicit=false -o "$out/$name.olean" "$out/$name.lean" 2>&1 | tee "$out/$name.log"
  test -s "$out/$name.olean"
  if grep -E 'sorryAx|error:|warning:' "$out/$name.log"; then exit 1; fi
done
