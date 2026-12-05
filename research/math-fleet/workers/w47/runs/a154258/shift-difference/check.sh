#!/usr/bin/env bash
set -uo pipefail
packet=$1
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
result=0
for name in NearDifference GapRectangle98 FiniteGap98 GapWitnesses LeastGap98 ModularDifference98 SharedRecurrence ProgressionLower SparseDistances SparseGoodStep InfiniteOffsets ParityGapReduction ParityGapData ParityGaps EvenOddSignature SignedFibonacci; do
  cp "$packet/$name.lean" "$build/$name.lean" || exit 1
  sha256sum "$build/$name.lean"
  lean -j1 --root="$build" -o "$build/$name.olean" -DautoImplicit=false "$build/$name.lean" 2>&1 | tee "$build/$name.log"
  code=${PIPESTATUS[0]}
  echo "lean_exit=$code path=$name.lean"
  if [ "$code" -ne 0 ] || grep -Eq "(warning:|sorryAx|Lean.ofReduceBool)" "$build/$name.log"; then result=1; fi
done

exit "$result"
