import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence

/-- A negative abscissa value isolates the leading polynomial term. -/
theorem negative_polynomial_value
    {k L : Type*} [Field k] [Field L]
    (ν : AddValuation L (WithTop ℤ)) (g : k[X] →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → ν (g (C a)) = 0)
    (m : ℤ) (negative : m < 0) (abscissa : ν (g X) = (m : WithTop ℤ))
    (P : k[X]) (nonzero : P ≠ 0) :
    ν (g P) = ((m * (P.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  have leading :
      ν (g (C P.leadingCoeff * X ^ P.natDegree)) =
        ((m * (P.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [map_mul, map_pow, ν.map_mul, ν.map_pow,
      coefficients _ (leadingCoeff_ne_zero.mpr nonzero), abscissa, zero_add,
      ← WithTop.coe_nsmul]
    norm_num [nsmul_eq_mul, mul_comm]
  have decomposition := congrArg g P.eraseLead_add_C_mul_X_pow
  rw [map_add] at decomposition
  rw [← decomposition]
  by_cases erased : P.eraseLead = 0
  · simpa [erased] using leading
  have degree := P.eraseLead_natDegree_lt_or_eraseLead_eq_zero.resolve_right erased
  have lower := negative_polynomial_value ν g coefficients m negative abscissa P.eraseLead erased
  have comparison :
      ν (g (C P.leadingCoeff * X ^ P.natDegree)) < ν (g P.eraseLead) := by
    rw [leading, lower]
    exact WithTop.coe_lt_coe.mpr
      (mul_lt_mul_of_neg_left (by exact_mod_cast degree) negative)
  rw [ν.map_add_eq_of_lt_right comparison, leading]
termination_by P.natDegree

theorem nonnegative_polynomial_value
    {k L : Type*} [Field k] [Field L]
    (ν : AddValuation L (WithTop ℤ)) (g : k[X] →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → ν (g (C a)) = 0)
    (abscissa : 0 ≤ ν (g X)) (P : k[X]) :
    0 ≤ ν (g P) := by
  have coefficient (a : k) : 0 ≤ ν (g (C a)) := by
    by_cases zero : a = 0
    · simp [zero]
    · rw [coefficients a zero]
  refine Polynomial.induction_on' P ?_ ?_
  · intro U V hU hV
    rw [map_add]
    exact ν.map_le_add hU hV
  · intro n a
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ν.map_mul, ν.map_pow]
    exact add_nonneg (coefficient a) (nsmul_nonneg abscissa n)

/-- Every pole of the quintic abscissa has even order, and the
ordinate has the corresponding order five. -/
theorem odd_curve_pole_orders
    {k L : Type*} [Field k] [Field L]
    (ν : AddValuation L (WithTop ℤ)) (g : k[X] →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → ν (g (C a)) = 0)
    (P : k[X]) (degree : P.natDegree = 5)
    (y : L) (point : y ^ 2 = g P) (pole : ν (g X) < 0) :
    ∃ e : ℤ, 0 < e ∧ ν (g X) = ((-2 * e : ℤ) : WithTop ℤ) ∧
      ν y = ((-5 * e : ℤ) : WithTop ℤ) := by
  have nonzero : P ≠ 0 := by
    intro zero
    simp [zero] at degree
  have finiteX : ν (g X) ≠ ⊤ := by
    intro top
    simp [top] at pole
  let a := (ν (g X)).untop finiteX
  have valueX : (a : WithTop ℤ) = ν (g X) := WithTop.coe_untop _ _
  have negative : a < 0 := WithTop.coe_lt_coe.mp (by rwa [valueX])
  have equation := congrArg ν point
  rw [ν.map_pow, two_nsmul, negative_polynomial_value ν g coefficients a negative valueX.symm
    P nonzero, degree] at equation
  have finiteY : ν y ≠ ⊤ := by
    intro top
    rw [top, top_add] at equation
    exact WithTop.coe_ne_top equation.symm
  let b := (ν y).untop finiteY
  have valueY : (b : WithTop ℤ) = ν y := WithTop.coe_untop _ _
  rw [← valueY, ← WithTop.coe_add] at equation
  have integer_equation := WithTop.coe_injective equation
  norm_num at integer_equation
  let e : ℤ := -a / 2
  have positive : 0 < e := by dsimp [e]; omega
  have abscissa_order : a = -2 * e := by dsimp [e]; omega
  have ordinate_order : b = -5 * e := by dsimp [e]; omega
  refine ⟨e, positive, ?_, ?_⟩
  · rw [← valueX, abscissa_order]
  · rw [← valueY, ordinate_order]

/-- A regular abscissa forces a regular ordinate on the same model. -/
theorem odd_curve_integral_coordinates
    {k L : Type*} [Field k] [Field L]
    (ν : AddValuation L (WithTop ℤ)) (g : k[X] →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → ν (g (C a)) = 0)
    (P : k[X]) (y : L) (point : y ^ 2 = g P)
    (abscissa : 0 ≤ ν (g X)) : 0 ≤ ν y := by
  by_contra! negative
  have finiteY : ν y ≠ ⊤ := by intro top; simp [top] at negative
  let b := (ν y).untop finiteY
  have valueY : (b : WithTop ℤ) = ν y := WithTop.coe_untop _ _
  have negativeB : b < 0 := WithTop.coe_lt_coe.mp (by rwa [valueY])
  have square_negative : ν (y ^ 2) < 0 := by
    rw [ν.map_pow, two_nsmul, ← valueY, ← WithTop.coe_add]
    apply WithTop.coe_lt_coe.mpr
    change b + b < 0
    omega
  rw [point] at square_negative
  exact not_lt_of_ge (nonnegative_polynomial_value ν g coefficients abscissa P) square_negative

/-- At a pole, translating either coordinate by a coefficient does
not change its pole order. -/
theorem odd_boundary_point_orders
    {k L : Type*} [Field k] [Field L]
    (ν : AddValuation L (WithTop ℤ)) (g : k[X] →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → ν (g (C a)) = 0)
    (x y : L) (e : ℤ) (positive : 0 < e)
    (abscissa : ν x = ((-2 * e : ℤ) : WithTop ℤ))
    (ordinate : ν y = ((-5 * e : ℤ) : WithTop ℤ)) (u v : k) :
    ν (x - g (C u)) = ((-2 * e : ℤ) : WithTop ℤ) ∧
      ν (y - g (C v)) = ((-5 * e : ℤ) : WithTop ℤ) := by
  have coefficient (a : k) : 0 ≤ ν (g (C a)) := by
    by_cases zero : a = 0
    · simp [zero]
    · rw [coefficients a zero]
  constructor
  · rw [ν.map_sub_eq_of_lt_left, abscissa]
    exact lt_of_lt_of_le (by rw [abscissa]; exact_mod_cast (show -2 * e < 0 by omega))
      (coefficient u)
  · rw [ν.map_sub_eq_of_lt_left, ordinate]
    exact lt_of_lt_of_le (by rw [ordinate]; exact_mod_cast (show -5 * e < 0 by omega))
      (coefficient v)

#print axioms negative_polynomial_value
#print axioms nonnegative_polynomial_value
#print axioms odd_curve_pole_orders
#print axioms odd_curve_integral_coordinates
#print axioms odd_boundary_point_orders

end BealCM.FiveFibre.ProjectiveCorrespondence
