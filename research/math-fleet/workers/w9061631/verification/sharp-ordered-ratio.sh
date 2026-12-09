#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
workspace="$PWD"
formal="$workspace/formal"
result="$workspace/result"
src="$workspace/source/research/math-fleet/workers/w9061631/research/weighted-equivalence"
mkdir -p "$result" "$formal/.lake/build/lib/lean"
test "$(git -C "$workspace/source" rev-parse HEAD)" = 54f895ce429b5dd854b0afbfe1d66786e52628f8
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(git hash-object "$src/ModularPowerBits.lean")" = f77f0f3cd4103480c9ac8321ea203f6808326c03
cp "$src/ModularPowerBits.lean" "$formal/"
sha256sum "$src/ModularPowerBits.lean" >>"$result/source-sha256.txt"
test "$(git hash-object "$src/OrderedPrimeDenominators.lean")" = f0c701f5552666871a41e7a3f39b3abe7ccf2057
cp "$src/OrderedPrimeDenominators.lean" "$formal/"
sha256sum "$src/OrderedPrimeDenominators.lean" >>"$result/source-sha256.txt"
test "$(git hash-object "$src/RatioAnchorPrime.lean")" = 0f36c69e60195d9b532ed94bd59c9a51bf5f25a0
cp "$src/RatioAnchorPrime.lean" "$formal/"
sha256sum "$src/RatioAnchorPrime.lean" >>"$result/source-sha256.txt"
test "$(git hash-object "$src/RegisteredOrderedGap.lean")" = c3ad95ef4faa437dbdb64193dfd332ab891d3933
cp "$src/RegisteredOrderedGap.lean" "$formal/"
sha256sum "$src/RegisteredOrderedGap.lean" >>"$result/source-sha256.txt"
test "$(git hash-object "$src/ShortConductorTable.lean")" = d54ccd396d8ec7cc488ad39305d51b2d8abddf6d
cp "$src/ShortConductorTable.lean" "$formal/"
sha256sum "$src/ShortConductorTable.lean" >>"$result/source-sha256.txt"
(cd "$formal" && lean --version) | tee "$result/lean-version.txt"
grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 "$result/lean-version.txt"
status=0
runmod() {
  local name=$1 rc=0
  printf 'lake env lean -DwarningAsError=true -o .lake/build/lib/lean/%s.olean %s.lean\n' "$name" "$name" >"$result/$name-command.txt"
  (cd "$formal" && lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/$name.olean" "$name.lean") >"$result/$name.stdout" 2>"$result/$name.stderr" || rc=$?
  printf '%d\n' "$rc" >"$result/$name-exit.txt"
  cat "$result/$name.stdout" "$result/$name.stderr"
  return "$rc"
}
runmod OrderedPrimeDenominators || status=1
runmod ShortConductorTable || status=1
runmod ModularPowerBits || status=1
if [[ -s "$formal/.lake/build/lib/lean/ModularPowerBits.olean" ]]; then runmod RatioAnchorPrime || status=1; fi
if [[ $status == 0 ]]; then
  runmod RegisteredOrderedGap || status=1
  if [[ $status == 0 ]]; then
    cat >"$formal/SharpAudit.lean" <<'LEAN'
import RegisteredOrderedGap
#print axioms ModularPowerBits.certified
#print axioms SierpinskiShortRatios.classified_of_arithmetic
#print axioms SierpinskiOrderedEgyptian.ordered_iff_divisor_pair
#print axioms SierpinskiOrderedEgyptian.sharp_middle_gap
#print axioms SierpinskiRatioPrime.anchor_prime
#print axioms SierpinskiRegisteredRatio.masked_gap
#print axioms SierpinskiRegisteredRatio.equality_example
LEAN
    runmod SharpAudit || status=1
    if grep -Eq 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' "$result/SharpAudit.stdout"; then status=1; fi
  fi
fi
exit "$status"
