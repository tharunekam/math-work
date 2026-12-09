import FiveDoubleCoverBase
import Mathlib.Algebra.Polynomial.RingDivision

open Polynomial
namespace BealCM.FiveFibre.FormalPicard
noncomputable section

/-- A simple rational branch prevents the quadratic norm from vanishing.
Root multiplicity supplies the parity obstruction even for a sextic. -/
theorem simple_branch_domain {R : Type*} [CommRing R] [IsDomain R]
    (P Q : R[X]) (r : R) (factor : P = (X - C r) * Q)
    (simple : Q.eval r ≠ 0) : IsDomain (IntegralTower.doubleCover P) := by
  have hQ : Q ≠ 0 := by
    intro h
    simp [h] at simple
  have hP : P ≠ 0 := by
    rw [factor]
    exact mul_ne_zero (X_sub_C_ne_zero r) hQ
  have multiplicity : P.rootMultiplicity r = 1 := by
    rw [factor, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero r) hQ),
      rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero simple, add_zero]
  let B := IntegralTower.doubleCover P
  have norm_kernel (z : B) (h : QuadraticAlgebra.norm z = 0) : z = 0 := by
    rw [QuadraticAlgebra.norm_def] at h
    have square : z.re ^ 2 = P * z.im ^ 2 := by linear_combination h
    by_cases hi : z.im = 0
    · exact QuadraticAlgebra.ext (by simpa [hi] using square) hi
    have hr : z.re ≠ 0 := by
      intro hz
      have bad : P * z.im ^ 2 = 0 := by simpa [hz] using square.symm
      exact (mul_ne_zero hP (pow_ne_zero 2 hi)) bad
    have order := congrArg (fun U : R[X] => U.rootMultiplicity r) square
    rw [rootMultiplicity_mul (mul_ne_zero hP (pow_ne_zero 2 hi)), multiplicity,
      pow_two, rootMultiplicity_mul (mul_ne_zero hr hr),
      pow_two, rootMultiplicity_mul (mul_ne_zero hi hi)] at order
    omega
  haveI : NoZeroDivisors B := {
    eq_zero_or_eq_zero_of_mul_eq_zero := by
      intro u v h
      have e := congrArg QuadraticAlgebra.norm h
      rw [map_mul, QuadraticAlgebra.norm_zero] at e
      exact (mul_eq_zero.mp e).imp (norm_kernel u) (norm_kernel v) }
  exact NoZeroDivisors.to_isDomain

/-- Distinct labelled factors produce an actual domain for the Frey sextic
over every coefficient field containing its branch points. -/
theorem separated_sextic_domain {R : Type*} [CommRing R] [IsDomain R]
    (s : R) (r : Fin 5 → R) (separated : ∀ j, s ≠ r j) :
    IsDomain (IntegralTower.doubleCover
      ((X - C s) * ∏ j : Fin 5, X - C (r j))) := by
  apply simple_branch_domain _ _ s rfl
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (separated j))

#print axioms simple_branch_domain
#print axioms separated_sextic_domain
end
end BealCM.FiveFibre.FormalPicard
