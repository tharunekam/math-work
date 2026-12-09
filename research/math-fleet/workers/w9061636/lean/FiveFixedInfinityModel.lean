import FiveIntegralSmoothCharts
import Mathlib.Tactic

open Polynomial
open scoped BigOperators

namespace BealCM.FiveFibre.IntegralTower

noncomputable section

def fixedInfinityScale {R : Type*} [CommRing R] (W : Fin 5 → Rˣ) : Rˣ :=
  ∏ j : Fin 5, W j

def fixedInfinityRoots {R : Type*} [CommRing R]
    (A : Rˣ) (E : Fin 5 → R) (W : Fin 5 → Rˣ) (j : Fin 5) : R :=
  (fixedInfinityScale W : R) * (A : R) * E j * (↑(W j)⁻¹ : R)

def fixedInfinityBranch {R : Type*} [CommRing R]
    (A : Rˣ) (E : Fin 5 → R) (W : Fin 5 → Rˣ) : R[X] :=
  ∏ j : Fin 5, X - C (fixedInfinityRoots A E W j)

theorem fixed_infinity_monic {R : Type*} [CommRing R]
    (A : Rˣ) (E : Fin 5 → R) (W : Fin 5 → Rˣ) :
    (fixedInfinityBranch A E W).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)

theorem fixed_infinity_degree {R : Type*} [CommRing R] [Nontrivial R]
    (A : Rˣ) (E : Fin 5 → R) (W : Fin 5 → Rˣ) :
    (fixedInfinityBranch A E W).natDegree = 5 := by
  rw [fixedInfinityBranch, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
  simp

/-- The exceptional sextic branch is sent to infinity by a coordinate
change that is the identity on the closed fibre. -/
theorem fixed_infinity_field_equation
    {K : Type*} [Field K] (A lambda : K) (E : Fin 5 → K)
    (factors : ∀ j, A + lambda * E j ≠ 0)
    (t v : K) (denominator : A + lambda * t ≠ 0)
    (point : v ^ 2 = (A + lambda * t) * ∏ j : Fin 5, (t - E j)) :
    let D := ∏ j : Fin 5, (A + lambda * E j)
    (D ^ 2 * A ^ 5 * v / (A + lambda * t) ^ 3) ^ 2 =
      ∏ j : Fin 5,
        (D * A * t / (A + lambda * t) - D * A * E j / (A + lambda * E j)) := by
  let D := ∏ j : Fin 5, (A + lambda * E j)
  have nonzeroD : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => factors j)
  have difference (j : Fin 5) :
      D * A * t / (A + lambda * t) - D * A * E j / (A + lambda * E j) =
        D * A ^ 2 * (t - E j) /
          ((A + lambda * t) * (A + lambda * E j)) := by
    field_simp [denominator, factors j]
    <;> ring
  change (D ^ 2 * A ^ 5 * v / (A + lambda * t) ^ 3) ^ 2 = _
  simp_rw [difference]
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (D ^ 2 * A ^ 5 * v / (A + lambda * t) ^ 3) ^ 2 =
    D ^ 5 * (A ^ 2) ^ 5 * (∏ j : Fin 5, (t - E j)) /
      ((A + lambda * t) ^ 5 * D)
  have left :
      (D ^ 2 * A ^ 5 * v / (A + lambda * t) ^ 3) ^ 2 =
        D ^ 4 * A ^ 10 * v ^ 2 / (A + lambda * t) ^ 6 := by ring
  rw [left, point]
  field_simp [denominator, nonzeroD]
  <;> ring

theorem fixed_infinity_reduction
    {R k : Type*} [CommRing R] [Field k] [CharP k 5]
    (red : R →+* k) (lambda : R) (A : Rˣ)
    (E : Fin 5 → R) (W : Fin 5 → Rˣ)
    (values : ∀ j, (W j : R) = (A : R) + lambda * E j)
    (redA : red (A : R) = 1) (redLambda : red lambda = 0)
    (redE : ∀ j, red (E j) = (j.val : k)) :
    red (fixedInfinityScale W : R) = 1 ∧
      (∀ j, red (fixedInfinityRoots A E W j) = (j.val : k)) ∧
      (fixedInfinityBranch A E W).map red = X ^ 5 - X := by
  have redW (j : Fin 5) : red (W j : R) = 1 := by
    rw [values, map_add, map_mul, redA, redLambda, zero_mul, add_zero]
  have redInverse (j : Fin 5) : red (↑(W j)⁻¹ : R) = 1 := by
    have equation := congrArg red (Units.val_mul_inv (W j))
    simpa only [map_mul, map_one, redW, one_mul] using equation
  have redD : red (fixedInfinityScale W : R) = 1 := by
    simp [fixedInfinityScale, redW]
  have roots (j : Fin 5) : red (fixedInfinityRoots A E W j) = (j.val : k) := by
    simp only [fixedInfinityRoots, map_mul, redD, redA, redInverse, redE,
      one_mul, mul_one]
  refine ⟨redD, roots, ?_⟩
  have polynomial := (reduced_chart_polynomials red (1 : R) (0 : R)
    (fixedInfinityRoots A E W) (map_one red) (map_zero red) roots).1
  simpa only [affineBranch, C_1, C_0, zero_mul, add_zero, one_mul,
    fixedInfinityBranch] using polynomial

/-- All integral points retain their closed coordinates because every
denominator in the fixed-infinity chart is a unit with residue one. -/
theorem fixed_infinity_coordinate_reduction
    {R k : Type*} [CommRing R] [Field k]
    (red : R →+* k) (A D B : Rˣ) (lambda t v : R)
    (valueB : (B : R) = (A : R) + lambda * t)
    (redA : red (A : R) = 1) (redD : red (D : R) = 1)
    (redLambda : red lambda = 0) :
    red ((D : R) * (A : R) * t * (↑B⁻¹ : R)) = red t ∧
      red ((D : R) ^ 2 * (A : R) ^ 5 * v * (↑B⁻¹ : R) ^ 3) = red v := by
  have redB : red (B : R) = 1 := by
    rw [valueB, map_add, map_mul, redA, redLambda, zero_mul, add_zero]
  have inverse : red (↑B⁻¹ : R) = 1 := by
    have equation := congrArg red (Units.val_mul_inv B)
    simpa only [map_mul, map_one, redB, one_mul] using equation
  simp only [map_mul, map_pow, redD, redA, inverse, one_pow, one_mul, mul_one,
    and_self]

#print axioms fixed_infinity_monic
#print axioms fixed_infinity_degree
#print axioms fixed_infinity_field_equation
#print axioms fixed_infinity_reduction
#print axioms fixed_infinity_coordinate_reduction

end
end BealCM.FiveFibre.IntegralTower
