#!/usr/bin/env bash
# Run via lake env bash from the pinned formal-conjectures checkout.
set -uo pipefail
packet=$1
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
rc=0
for source in periods/CoverBridge periods/PeriodicHoles positive/Positive counting/Counting lifting/RankLift even-search/Orientation criterion/Classification criterion/LocalCriterion finite-certificate/FiniteCertificate finite-certificate/FactorBridge finite-prefix/FinitePrefix density/SupportDensity two-prime/Support two-prime/SupportedRep prime-cover-criterion/PrimeCoverCriterion sparse-count/QuadraticLower sparse-count/SparseBounds sparse-count/ExactGap sparse-count/OffDiagonal sparse-count/CollisionCount sparse-count/PeriodRectangle sparse-count/PeriodicDistinct sparse-count/NumericHeight sparse-count/ExactClass sparse-count/SharpLog stride-census/FiveEscape stride-census/ManyEscape stride-census/StateEscape stride-census/StateExceptions weighted-cover/conditional-10000/GroupEscape weighted-cover/third-largest/TwoOrbitSizes stride-census/OddFiberBudget weighted-cover/third-largest/ThreeOrbitSizes weighted-cover/third-largest/NormalizedOrbitSizes weighted-cover/third-largest/ThreeOrbitSharp weighted-cover/third-largest/ThreePeriodReduction cardinal-25/period-complete/CofactorSingleton density/LogHarmonic sparse-count/DyadicSparse bit-prefix/ShiftBits bit-prefix/PeriodicMask bit-prefix/BitSieveData bit-prefix/BitSieve bit-prefix/BitData65535 bit-prefix/Prefix65535 bit-prefix/BitWords1000000 bit-prefix/BitFactors bit-prefix/CorePrefix bit-prefix/CoreMathlib bit-prefix/Core65535 bit-prefix/Exact65535 factorial-block/Blocks factorial-block/GapTransfer factorial-block/FibonacciGap prime-mask/GeometricMask bit-prefix/DivisorBasis bit-prefix/basis/TrialGroup00 bit-prefix/basis/TrialGroup01 bit-prefix/basis/TrialGroup02 bit-prefix/basis/TrialGroup03 bit-prefix/basis/TrialGroup04 bit-prefix/basis/TrialGroup05 bit-prefix/basis/TrialGroup06 bit-prefix/basis/TrialGroup07 bit-prefix/basis/TrialGroup08 bit-prefix/basis/TrialGroup09 bit-prefix/basis/TrialGroup10 bit-prefix/basis/TrialGroup11 bit-prefix/basis/TrialGroup12 bit-prefix/basis/TrialGroup13 bit-prefix/basis/TrialGroup14 bit-prefix/basis/TrialGroup15 bit-prefix/basis/TrialGroup16 bit-prefix/basis/TrialGroup17 bit-prefix/basis/TrialGroup18 bit-prefix/basis/TrialGroup19 bit-prefix/basis/TrialGroup20 bit-prefix/basis/CoverMillion bit-prefix/basis/BasisSmall bit-prefix/basis/BasisAggregate bit-prefix/basis/BasisRange00 bit-prefix/basis/BasisRange01 bit-prefix/basis/BasisRange02 bit-prefix/basis/BasisRange03 bit-prefix/basis/BasisRange04 bit-prefix/basis/BasisRange05 bit-prefix/basis/BasisRange06 bit-prefix/basis/BasisRange07 bit-prefix/basis/BasisRange08 bit-prefix/basis/BasisRange09 bit-prefix/basis/BasisRange10 bit-prefix/basis/BasisRange11 bit-prefix/basis/BasisRange12 bit-prefix/basis/BasisRange13 bit-prefix/basis/BasisRange14 bit-prefix/basis/BasisRange15 bit-prefix/basis/BasisRange16 bit-prefix/basis/BasisRange17 bit-prefix/basis/BasisRange18 bit-prefix/basis/BasisRange19 bit-prefix/basis/BasisRange20 bit-prefix/basis/BasisRange21 bit-prefix/basis/BasisRange22 bit-prefix/basis/BasisRange23 bit-prefix/basis/BasisRange24 bit-prefix/basis/BasisRange25 bit-prefix/basis/BasisRange26 bit-prefix/basis/BasisRange27 bit-prefix/basis/BasisRange28 bit-prefix/basis/BasisRange29 bit-prefix/basis/BasisRange30 bit-prefix/basis/BasisRange31 bit-prefix/basis/TrialMillion bit-prefix/basis/CoreBasisMillion bit-prefix/basis/ExactBasisMillion; do
    name=${source##*/}
    cp "$packet/$source.lean" "$build/$name.lean" || exit 1
    sha256sum "$build/$name.lean"
    code=0
    lean --root="$build" -o "$build/$name.olean" -DautoImplicit=false "$build/$name.lean" 2>&1 | tee "$build/$name.log"
    code=${PIPESTATUS[0]}
    if grep -wq sorryAx "$build/$name.log"; then code=1; fi
    echo "lean_exit=$code path=$source.lean"
    if [ "$code" -ne 0 ]; then rc=1; fi
done
exit "$rc"
