/-!
# Generic rational cyclotomic integrality

The numerator parity theorem is combined with the exact, unchanged w07
normalization. This module makes only the coefficient base change and the
generic integration steps; it does not reimplement denominator clearing.
-/

open scoped BigOperators

namespace OMA.Research.A086811.RationalIntegrality

/-- Rational cyclotomic coefficients are the casts of integer coefficients.
The final definitional step closes the ring-hom application explicitly. -/
theorem cyclotomic_coeff_rat_eq_int_cast (d n : ℕ) :
    (Polynomial.cyclotomic d ℚ).coeff n =
      (((Polynomial.cyclotomic d ℤ).coeff n : ℤ) : ℚ) := by
  rw [← Polynomial.map_cyclotomic_int d ℚ, Polynomial.coeff_map] <;> rfl

/-- The rational cyclotomic average has exactly the integer-coefficient
shape handled by the existing normalization theorem. -/
theorem cyclotomic_average_eq_weightedAverage (M n q : ℕ) :
    (M : ℚ) * ∑ d ∈ M.divisors,
        ((Polynomial.cyclotomic d ℚ).coeff n +
          (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) =
      _root_.OMA.Research.A086811.weightedAverage M
        (fun d => (Polynomial.cyclotomic d ℤ).coeff n +
          (Polynomial.cyclotomic (d * q) ℤ).coeff n) := by
  simp only [_root_.OMA.Research.A086811.weightedAverage,
    cyclotomic_coeff_rat_eq_int_cast, Int.cast_add]

end OMA.Research.A086811.RationalIntegrality
