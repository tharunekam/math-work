#!/usr/bin/env bash
set -euo pipefail
src=$1
out=$(mktemp -d)
export LEAN_PATH="$out:${LEAN_PATH:-}"
failed=0
for rel in multiplicity/{FiniteFibers,FiberBudget,ProductFamilies,FibonacciBounds,DyadicWitnesses,FiniteAvoidance,BinomialBudget,IntegralPrimeScale,PrimeSupply} prime-occupancy/{ManyFibers,AdditiveIncidence,PeriodicShiftGrid,PeriodicHeavy,IncidenceBudgets,PrefixDensityBudget,PrefixDensityCore,EveryLargePrefix,ExactPrefixDensity,DiscardSmall,NearPrimeDensity,EveryPrefixNear,ExactNearPrimes,RelativeDeficit,EveryRelativePrimes,ExactRelativePrimes,ResidueData} positive/Positive prime-occupancy/ExactPeriodicHeavy porous-shifts/{PorousBands,LacunaryBands,SumBands,CoreFibonacciPorosity,WindowCorollaries,NatFibPorosity} prime-occupancy/{OccupancyWeights,SeedWindow}; do
  name=${rel##*/}
  cp "$src/$rel.lean" "$out/$name.lean"
  printf '\nmodule=%s source_blob=%s\n' "$rel" "$(git hash-object "$out/$name.lean")"
  code=0
  lean --root="$out" -j1 -DautoImplicit=false -o "$out/$name.olean" "$out/$name.lean" > "$out/$name.log" 2>&1 || code=$?
  cat "$out/$name.log"
  echo "module_exit=$code"
  if [[ "$code" != 0 || ! -s "$out/$name.olean" ]] || ! python3 - "$out/$name.log" <<'PY'
import pathlib, re, sys
s = pathlib.Path(sys.argv[1]).read_text()
assert not re.search(r'sorryAx|error(?:\([^)]*\))?:|warning:', s), s
reported = re.findall(r'depends on axioms: \[([^\]]*)\]', s)
assert reported or 'does not depend on any axioms' in s, s
assert all(set(line.split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'} for line in reported), s
PY
  then
    failed=1
  fi
done
echo "checker_exit=$failed"
exit "$failed"
