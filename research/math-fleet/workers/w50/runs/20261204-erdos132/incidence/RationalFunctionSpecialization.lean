import PolynomialSpecialization

namespace Erdos132.PolynomialSpecialization

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

variable {σ : Type*}

/-- Rational functions in algebraically independent real parameters may use
different polynomial denominators at every site. Clearing them all at once
preserves the exact zero set of squared-distance differences. -/
theorem rare_of_rational_function_coordinates (A : Finset Plane)
    (value : Poly σ →+* ℝ) (faithful : Function.Injective value)
    (numer : Plane → Poly σ × Poly σ) (denom : Plane → Poly σ)
    (nz : ∀ x ∈ A, value (denom x) ≠ 0)
    (coords : ∀ x ∈ A, value (numer x).1 = value (denom x) * x 0 ∧
      value (numer x).2 = value (denom x) * x 1) :
    A.card ≤ 2 ^ (rareDistances A).card := by
  classical
  let T := ∏ x ∈ A, denom x
  have divides (x : Plane) (hx : x ∈ A) : denom x ∣ T := dvd_prod_of_mem denom hx
  let factor (x : Plane) : Poly σ := if h : x ∈ A then (divides x h).choose else 0
  have product (x : Plane) (hx : x ∈ A) : denom x * factor x = T := by
    simpa only [factor, dif_pos hx] using (divides x hx).choose_spec.symm
  have positive_denominator : value T ≠ 0 := by
    simpa only [T, map_prod] using Finset.prod_ne_zero_iff.mpr nz
  apply rare_of_polynomial_coordinates A
    (fun x => (factor x * (numer x).1, factor x * (numer x).2)) value faithful
    (value T) positive_denominator
  intro x hx
  constructor
  · change value (factor x * (numer x).1) = _
    rw [map_mul, (coords x hx).1, ← product x hx, map_mul]
    ring
  · change value (factor x * (numer x).2) = _
    rw [map_mul, (coords x hx).2, ← product x hx, map_mul]
    ring

end Erdos132.PolynomialSpecialization

#print axioms Erdos132.PolynomialSpecialization.rare_of_rational_function_coordinates
