import FiveRealCorrespondenceScaled
import FiveMoveInfinityHensel
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic.FinCases

open Polynomial

namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.GeometricOdd

section Polynomial
variable {R : Type*} [CommRing R]

/-- The actual integral quadratic in the normalized difference coordinate. -/
noncomputable def scaledCorrespondencePolynomial (A rho s V fiveFactor u : R) : R[X] :=
  C (4 * s ^ 2) * X ^ 2 +
    C (u ^ 2 * (rho + u ^ 4 * fiveFactor) * s ^ 3 -
      u ^ 3 * (u ^ 4 * rho + 1) * V +
      u ^ 2 * (rho + u ^ 4 * fiveFactor) * A) * X +
    C (2 * rho * s ^ 4 - 2 * u * s * V +
      (4 * rho + 2 * u ^ 4 * fiveFactor) * A * s)

theorem scaled_polynomial_eval (A rho s V d fiveFactor u : R) :
    (scaledCorrespondencePolynomial A rho s V fiveFactor u).eval d =
      scaledCorrespondence A rho s V d fiveFactor u := by
  simp only [scaledCorrespondencePolynomial, eval_add, eval_mul, eval_C,
    eval_pow, eval_X]
  dsimp [scaledCorrespondence]
  ring

end Polynomial

section Residue
variable {R k : Type*} [CommRing R] [Field k] [CharP k 5]

private theorem residue_two_nonzero : (2 : k) ≠ 0 := by
  intro zero
  have five : (5 : k) = 0 := CharP.cast_eq_zero k 5
  have impossible : (1 : k) = 0 := by linear_combination five - 2 * zero
  exact one_ne_zero impossible

theorem scaled_polynomial_reduction (red : R →+* k)
    (A rho s V fiveFactor u : R)
    (uniformizer : red u = 0) (parameter : red A = 0) (root : red rho = 2) :
    (scaledCorrespondencePolynomial A rho s V fiveFactor u).map red =
      C (4 * (red s) ^ 2) *
        ((X - C (2 * red s)) * (X + C (2 * red s))) := by
  have five : (5 : k[X]) = 0 := CharP.cast_eq_zero k[X] 5
  simp only [scaledCorrespondencePolynomial, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C]
  simp only [_root_.map_add, _root_.map_sub, _root_.map_mul, _root_.map_pow,
    _root_.map_ofNat, uniformizer, parameter, root]
  norm_num
  linear_combination 4 * (C (red s)) ^ 4 * five

theorem scaled_polynomial_leading_unit (red : R →+* k) [IsLocalHom red]
    (s : R) (abscissa : red s ≠ 0) : IsUnit (4 * s ^ 2) := by
  apply (isUnit_map_iff red _).mp
  apply isUnit_iff_ne_zero.mpr
  have four : (4 : k) ≠ 0 := by
    have identity : (4 : k) = 2 * 2 := by ring
    rw [identity]
    exact mul_ne_zero residue_two_nonzero residue_two_nonzero
  simpa only [map_mul, map_pow, map_ofNat] using
    mul_ne_zero four (pow_ne_zero 2 abscissa)

theorem normalized_scaled_reduction (red : R →+* k)
    (A rho s V fiveFactor u : R) (leading : Rˣ)
    (leading_value : (leading : R) = 4 * s ^ 2)
    (uniformizer : red u = 0) (parameter : red A = 0) (root : red rho = 2) :
    ((C (↑leading⁻¹ : R) *
      scaledCorrespondencePolynomial A rho s V fiveFactor u).map red) =
        (X - C (2 * red s)) * (X + C (2 * red s)) := by
  have inverse : red (↑leading⁻¹ : R) * (4 * (red s) ^ 2) = 1 := by
    calc
      _ = red (↑leading⁻¹ : R) * red (leading : R) := by
        rw [leading_value]
        simp only [map_mul, map_pow, map_ofNat]
      _ = 1 := by rw [← map_mul]; simp
  rw [Polynomial.map_mul, map_C,
    scaled_polynomial_reduction red A rho s V fiveFactor u uniformizer parameter root,
    ← mul_assoc, ← map_mul, inverse, map_one, one_mul]

end Residue

section Integral
variable {R : Type*} [CommRing R] [IsDomain R]

theorem normalized_scaled_monic (A rho s V fiveFactor u : R) (leading : Rˣ)
    (leading_value : (leading : R) = 4 * s ^ 2) :
    (C (↑leading⁻¹ : R) *
      scaledCorrespondencePolynomial A rho s V fiveFactor u).Monic ∧
    (C (↑leading⁻¹ : R) *
      scaledCorrespondencePolynomial A rho s V fiveFactor u).natDegree = 2 := by
  let P := scaledCorrespondencePolynomial A rho s V fiveFactor u
  have coefficient : P.coeff 2 = 4 * s ^ 2 := by
    simp only [P, scaledCorrespondencePolynomial, coeff_add, coeff_C_mul,
      coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have degree : P.natDegree = 2 := natDegree_eq_of_le_of_coeff_ne_zero
    (by dsimp [P, scaledCorrespondencePolynomial]; compute_degree!)
    (by rw [coefficient, ← leading_value]; exact leading.ne_zero)
  have leading_coefficient : P.leadingCoeff = (leading : R) := by
    rw [leadingCoeff, degree, coefficient, ← leading_value]
  exact ⟨monic_C_mul_of_mul_leadingCoeff_eq_one
    (by rw [leading_coefficient]; simp),
    (natDegree_C_mul_of_isUnit (leading⁻¹).isUnit P).trans degree⟩

end Integral

section Complete
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] [CharP k 5]

/-- Both branches of the actual integral quadratic lift, and their product
is the complete correspondence polynomial. -/
theorem scaled_correspondence_splits
    (red : R →+* k) (surjective : Function.Surjective red) [IsLocalHom red]
    (I : Ideal R) (kernel : RingHom.ker red = I) [IsAdicComplete I R]
    (A rho s V fiveFactor u : R)
    (uniformizer : red u = 0) (parameter : red A = 0) (root : red rho = 2)
    (abscissa : red s ≠ 0) :
    ∃ (leading : Rˣ) (d : Fin 2 → R),
      (leading : R) = 4 * s ^ 2 ∧
      (∀ i, red (d i) = if i = 0 then 2 * red s else -(2 * red s)) ∧
      Function.Injective d ∧
      (∀ i, scaledCorrespondence A rho s V (d i) fiveFactor u = 0) ∧
      scaledCorrespondencePolynomial A rho s V fiveFactor u =
        C (leading : R) * Finset.univ.prod (fun i : Fin 2 => X - C (d i)) := by
  classical
  obtain ⟨leading, leading_value⟩ := scaled_polynomial_leading_unit red s abscissa
  let P := scaledCorrespondencePolynomial A rho s V fiveFactor u
  let Q := C (↑leading⁻¹ : R) * P
  let E : Fin 2 → k := fun i => if i = 0 then 2 * red s else -(2 * red s)
  obtain ⟨monic, degree⟩ := normalized_scaled_monic A rho s V fiveFactor u
    leading leading_value
  have reduction : Q.map red =
      (X - C (2 * red s)) * (X + C (2 * red s)) :=
    normalized_scaled_reduction red A rho s V fiveFactor u leading leading_value
      uniformizer parameter root
  have roots (i : Fin 2) : (Q.map red).eval (E i) = 0 := by
    rw [reduction]
    fin_cases i <;> simp [E]
  have derivative (x : k) : (Q.map red).derivative.eval x = 2 * x := by
    rw [reduction]
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_X,
      derivative_C, sub_zero, add_zero, one_mul, mul_one, eval_add, eval_sub,
      eval_X, eval_C]
    ring
  have two : (2 : k) ≠ 0 := residue_two_nonzero
  have root_nonzero (i : Fin 2) : E i ≠ 0 := by
    fin_cases i <;> simp [E, mul_ne_zero two abscissa]
  have simple (i : Fin 2) : (Q.map red).derivative.eval (E i) ≠ 0 := by
    rw [derivative]
    exact mul_ne_zero two (root_nonzero i)
  have separated : 2 * red s ≠ -(2 * red s) := by
    intro equality
    have zero : (2 : k) * (2 * red s) = 0 := by linear_combination equality
    exact (mul_ne_zero two (mul_ne_zero two abscissa)) zero
  have labels_injective : Function.Injective E := by
    intro i j equality
    fin_cases i <;> fin_cases j <;> simp_all [E]
  obtain ⟨d, roots_lifted, residues⟩ :=
    lift_simple_roots red surjective I kernel Q monic E roots simple
  have injective : Function.Injective d := by
    intro i j equality
    apply labels_injective
    rw [← residues, ← residues, equality]
  have factorization := monic_factor_from_distinct_roots Q monic d injective roots_lifted
    (by simpa using degree)
  refine ⟨leading, d, leading_value, residues, injective, ?_, ?_⟩
  · intro i
    rw [← scaled_polynomial_eval]
    have equality := roots_lifted i
    change (C (↑leading⁻¹ : R) * P).eval (d i) = 0 at equality
    simp only [eval_mul, eval_C] at equality
    exact (mul_eq_zero.mp equality).resolve_left (leading⁻¹).ne_zero
  · calc
      P = C (leading : R) * Q := by
        dsimp [Q]
        rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
      _ = _ := by rw [factorization]

end Complete

#print axioms scaled_polynomial_eval
#print axioms scaled_polynomial_reduction
#print axioms scaled_polynomial_leading_unit
#print axioms normalized_scaled_reduction
#print axioms normalized_scaled_monic
#print axioms scaled_correspondence_splits

end BealCM.RealCorrespondence
