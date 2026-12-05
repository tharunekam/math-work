#!/usr/bin/env bash
# Run with lake env from the pinned formal-conjectures checkout.
set -euo pipefail
packet=$1
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
for name in compact-cover/FiniteCharacter compact-cover/PrimeCharacter compact-cover/Progression periods/PeriodicHoles compact-cover/FibonacciCriterion positive/Positive criterion/LocalCriterion compact-cover/CounterexampleEquivalence compact-cover/AdmissibleShifts index-obstructions/PrimeIndexStrips torus-lattice/ExceptionalDiamond; do
  src="$packet/$name.lean"
  short=${name##*/}
  printf 'source %s %s\n' "$name" "$(git hash-object "$src")"
  if grep -Ew 'sorry|admit|axiom|native_decide' "$src"; then exit 1; fi
  lean --root="$(dirname "$src")" -j1 -DautoImplicit=false -o "$out/$short.olean" "$src" 2>&1 | tee "$out/$short.log"
  test -s "$out/$short.olean"
  if grep -E 'sorryAx|warning:|error:' "$out/$short.log"; then exit 1; fi
done
