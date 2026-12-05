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

/-- A membership-only criterion for the fraction field. Each of the two
coordinates can have its own representation and denominator. -/
theorem rare_of_fraction_membership (A : Finset Plane) (value : Poly σ →+* ℝ)
    (faithful : Function.Injective value)
    (member : ∀ x ∈ A, ∀ i : Fin 2, ∃ a b : Poly σ,
      value b ≠ 0 ∧ value a = value b * x i) :
    A.card ≤ 2 ^ (rareDistances A).card := by
  classical
  have pick (x : Plane) (i : Fin 2) : ∃ a b : Poly σ,
      value b ≠ 0 ∧ (x ∈ A → value a = value b * x i) := by
    by_cases hx : x ∈ A
    · obtain ⟨a,b,hb,h⟩ := member x hx i
      exact ⟨a,b,hb,fun _ => h⟩
    · exact ⟨0,1,by simp,fun h => (hx h).elim⟩
  choose a b nz valid using pick
  apply rare_of_rational_function_coordinates A value faithful
    (fun x => (a x 0 * b x 1, a x 1 * b x 0)) (fun x => b x 0 * b x 1)
  · intro x _
    rw [map_mul]
    exact mul_ne_zero (nz x 0) (nz x 1)
  · intro x hx
    constructor
    · change value (a x 0 * b x 1) = value (b x 0 * b x 1) * x 0
      rw [map_mul, map_mul, valid x 0 hx]
      ring
    · change value (a x 1 * b x 0) = value (b x 0 * b x 1) * x 1
      rw [map_mul, map_mul, valid x 1 hx]
      ring

end Erdos132.PolynomialSpecialization

#print axioms Erdos132.PolynomialSpecialization.rare_of_rational_function_coordinates

#print axioms Erdos132.PolynomialSpecialization.rare_of_fraction_membership
