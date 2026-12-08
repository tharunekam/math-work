import UnitaryCommonSuccessors
import CommonFactorOrbit
import CommonSquarefree

/-! On the full recurring orbit of the level-24 residue, the common
53-component divisor of a unitary perfect number cannot be prime. -/

namespace UnitaryRecurringCommonFactor

/-- The successor obstruction at level 24 repeats at every level
congruent to 24 modulo 36,137,304. -/
theorem not_prime {n k t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : OutsidePrimeBalance.Unique53 n) (exponent : n.factorization 53 = 2^k*t)
    (odd : Odd t) (level : k % 36137304 = 24) : ¬ Nat.Prime ((53^(2^k)+1)/2) := by
  have three_simple : ¬9 ∣ n := fun hd =>
    (by decide : (3 : ℕ) ≠ 53) ((unique 3).mp ⟨by decide, by decide, hd⟩)
  intro prime
  exact CommonFactorSplit.not_prime_of_residue (CommonFactorOrbit.recurring_residue level)
    (UnitaryCommonSuccessors.ordinary_components h unique) three_simple
    (UnitaryCommonSuccessors.common_dvd h unique exponent odd)
    (UnitaryCommonSuccessors.elementary_iff_prime.mpr prime)

/-- Every level in this orbit forces a squarefree divisor with at least two
distinct prime factors in the unitary perfect number. -/
theorem split {n k t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : OutsidePrimeBalance.Unique53 n) (exponent : n.factorization 53 = 2^k*t)
    (odd : Odd t) (level : k % 36137304 = 24) :
    let F := (53^(2^k)+1)/2
    F ∣ n ∧ Squarefree F ∧ ¬ F.Prime ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ F ∧ q ∣ F := by
  have divides := UnitaryCommonSuccessors.common_dvd h unique exponent odd
  have composite := not_prime h unique exponent odd level
  exact ⟨divides, CommonSquarefree.common_squarefree (k := k) unique divides, composite,
    CommonSquarefree.common_distinct_primes (k := k) unique divides composite⟩

end UnitaryRecurringCommonFactor
