# A fourth full diagonal for the same seventh-power family

The term on ℓ=k+2 is 9·6^k·m+1. All even k are covered by 7. For k=2u+1 the nine CRT phases exhaust u modulo 30; the exact divisors and complete modulo-60 computation are in the checked source. The accumulated CRT modulus and residue also preserve ℓ=k−1, ℓ=k, ℓ=k+1, and the full quarter-plane ℓ≡k+1 (mod 4).

The theorem `Erdos203Work.FourthCover.finite_plus_four_diagonals_and_power_grid` uses the same multiplier for every point with any shared factor of its full modular certificate, the selected periodic families, the new diagonal, both exponents divisible by 7, and any finite additional list of positive coefficients. Its quantifier order allows the multiplier to depend on that finite list. The worker’s exact root still has infinitely many unprotected pairs.

The compact Lucas certificate in `../counterexample/LucasCounterexample.lean` proves primality of 23897185986673, obtained at k=4, ℓ=2 for the original multiplier 165952680463. Thus that original multiplier rigorously fails the root despite covering both whole adjacent diagonals.

Both modules passed Lean 4.33.1 in the pinned formal-conjectures/mathlib environment. For the accumulated module build, place DiagonalCover.olean, PeriodicDiagonal.olean and SeventhPower.olean on the Lean search path.
