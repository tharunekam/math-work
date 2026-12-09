import FiveDedekindOverringPlaces
import FiveFractionalDivisorOrder

open IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

variable {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]

/-- The projective divisor-order valuation and the stock adic
valuation have the same ring of integral elements. -/
theorem fractionalPlace_nonnegative_iff_adic
    (p : HeightOneSpectrum R) (x : L) :
    0 ≤ fractionalPlace p x ↔ p.valuation L x ≤ 1 := by
  by_cases zero : x = 0
  · simp [zero]
  rw [fractionalPlace_nonzero p x zero, adic_valuation_principal_count p x zero,
    ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
  exact WithTop.coe_le_coe

theorem adic_lt_one_iff_positive_principal_count
    (p : HeightOneSpectrum R) (x : L) (nonzero : x ≠ 0) :
    p.valuation L x < 1 ↔
      0 < FractionalIdeal.count L p (FractionalIdeal.spanSingleton R⁰ x) := by
  rw [adic_valuation_principal_count p x nonzero,
    ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

#print axioms fractionalPlace_nonnegative_iff_adic
#print axioms adic_lt_one_iff_positive_principal_count

end
end BealCM.FiveFibre.ProjectiveCorrespondence
