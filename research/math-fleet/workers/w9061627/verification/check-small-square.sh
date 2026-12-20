set -euo pipefail
base="$(pwd)"
out="$base/evidence"
src="$base/worker/$WORKER/research"
test "$(git -C mathlib rev-parse HEAD)" = "$MATHLIB"
test "$(git hash-object "$src/SingleDivisor.lean")" = 2421ff4a4625134e9377e915b243015eaba0779b
test "$(git hash-object "$src/SmallSquareDivisor.lean")" = e1254db4a4c1d600bbdccb798f408b99d0af8be1
test "$(git hash-object "$src/CoprimeFirstDenominator.lean")" = daffb8817810b93be28c4ad57b595f77c015b870
cp "$src/CoprimeFirstDenominator.lean" mathlib/CoprimeFirstDenominator.lean
cp "$src/SingleDivisor.lean" mathlib/SingleDivisor.lean
cp "$src/SmallSquareDivisor.lean" mathlib/SmallSquareDivisor.lean
cd mathlib
git -C "$base/worker" rev-parse HEAD > "$out/worker-commit.txt"
git rev-parse HEAD > "$out/mathlib-commit.txt"
shasum -a 256 SingleDivisor.lean SmallSquareDivisor.lean CoprimeFirstDenominator.lean | tee "$out/source-sha256.txt"
lake env lean -o SingleDivisor.olean SingleDivisor.lean 2>&1 | tee "$out/SingleDivisor.log"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD:$(lake env printenv LEAN_PATH)"
printf '%s\n' 'lean -o SmallSquareDivisor.olean SmallSquareDivisor.lean' > "$out/command.txt"
lean -o SmallSquareDivisor.olean SmallSquareDivisor.lean 2>&1 | tee "$out/SmallSquareDivisor.log"
lean -o CoprimeFirstDenominator.olean CoprimeFirstDenominator.lean 2>&1 | tee "$out/CoprimeFirstDenominator.log"
cat > SmallSquareAudit.lean <<'LEAN'
import CoprimeFirstDenominator
#print axioms SierpinskiSingleDivisor.coprime_two_family_criterion
#print axioms SierpinskiSingleDivisor.square_of_first_denominator
#print axioms SierpinskiSingleDivisor.weighted_complement
#print axioms SierpinskiSingleDivisor.small_square_of_first_denominator
LEAN
lean SmallSquareAudit.lean 2>&1 | tee "$out/Audit.log"
grep -F 'SierpinskiSingleDivisor.small_square_of_first_denominator' "$out/Audit.log"
if grep -Ei 'sorryAx|ofReduceBool|sorry|admit|warning|error' "$out/Audit.log" "$out/SmallSquareDivisor.log" "$out/CoprimeFirstDenominator.log"; then exit 1; fi
printf '0\n' > "$out/exit-status.txt"
