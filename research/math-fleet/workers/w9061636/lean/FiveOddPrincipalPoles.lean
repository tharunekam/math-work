import FiveOddBoundaryValuations
import FiveSmoothDivisorDegree

open Polynomial
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

private theorem valuation_add_eq_sub_of_ne
    {L : Type*} [Field L] (ν : AddValuation L (WithTop ℤ))
    {a b : L} (distinct : ν a ≠ ν b) : ν (a + b) = ν (a - b) := by
  rcases lt_or_gt_of_ne distinct with lower | higher
  · rw [ν.map_add_eq_of_lt_left lower,
      ν.map_sub_eq_of_lt_left lower]
  · rw [ν.map_add_eq_of_lt_right higher,
      ν.map_sub_eq_of_lt_right higher]

/-- Hyperelliptic conjugation preserves the pole order after every
finite ramified pullback of the unique infinity. -/
theorem odd_star_preserves_pole
    {k L : Type*} [Field k] [Field L] (P : k[X])
    (ν : AddValuation L (WithTop ℤ)) (j : doubleCover P →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → ν (j (scalar P a)) = 0)
    (e : ℤ) (positive : 0 < e)
    (abscissa : ν (j (xcoord P)) = ((-2 * e : ℤ) : WithTop ℤ))
    (ordinate : ν (j (ycoord P)) = ((-5 * e : ℤ) : WithTop ℤ))
    (a : doubleCover P) : ν (j a) = ν (j (star a)) := by
  let g := j.comp (algebraMap k[X] (doubleCover P))
  have decomposition :
      j a = g a.re + g a.im * j (ycoord P) := by
    change j a = j _ + j _ * j _
    rw [← map_mul, ← map_add]
    apply congrArg j
    apply QuadraticAlgebra.ext <;>
      simp [ycoord, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  have conjugate :
      j (star a) = g a.re - g a.im * j (ycoord P) := by
    change j (star a) = j _ - j _ * j _
    rw [← map_mul, ← map_sub]
    apply congrArg j
    apply QuadraticAlgebra.ext <;>
      simp [ycoord, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, star]
  rw [decomposition, conjugate]
  by_cases realZero : a.re = 0
  · simp [realZero]
  by_cases imaginaryZero : a.im = 0
  · simp [imaginaryZero]
  apply valuation_add_eq_sub_of_ne
  rw [negative_polynomial_value ν g coefficients (-2 * e) (by omega) abscissa
      a.re realZero,
    ν.map_mul,
    negative_polynomial_value ν g coefficients (-2 * e) (by omega) abscissa
      a.im imaginaryZero,
    ordinate, ← WithTop.coe_add]
  intro equality
  have integers := WithTop.coe_injective equality
  have impossible : -2 * (a.re.natDegree : ℤ) =
      -2 * (a.im.natDegree : ℤ) - 5 := by
    apply mul_left_cancel₀ (ne_of_gt positive)
    linear_combination integers
  omega

/-- Every actual regular function has pole order equal to the
quadratic norm degree times the ramification index. -/
theorem odd_regular_function_pole
    {k L : Type*} [Field k] [Field L]
    (P : k[X]) [IsDomain (doubleCover P)]
    (ν : AddValuation L (WithTop ℤ)) (j : doubleCover P →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → ν (j (scalar P a)) = 0)
    (e : ℤ) (positive : 0 < e)
    (abscissa : ν (j (xcoord P)) = ((-2 * e : ℤ) : WithTop ℤ))
    (ordinate : ν (j (ycoord P)) = ((-5 * e : ℤ) : WithTop ℤ))
    (a : doubleCover P) (nonzero : a ≠ 0) :
    ν (j a) =
      ((-e * ((QuadraticAlgebra.norm a).natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  let g := j.comp (algebraMap k[X] (doubleCover P))
  have norm_nonzero : QuadraticAlgebra.norm a ≠ 0 :=
    nonZeroDivisors.ne_zero (QuadraticAlgebra.norm_mem_nonZeroDivisors_iff.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr nonzero))
  have value := negative_polynomial_value ν g coefficients (-2 * e) (by omega)
    abscissa (QuadraticAlgebra.norm a) norm_nonzero
  change ν (j (algebraMap k[X] (doubleCover P) (QuadraticAlgebra.norm a))) = _ at value
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul, ν.map_mul,
    ← odd_star_preserves_pole P ν j coefficients e positive abscissa ordinate a] at value
  have finite : ν (j a) ≠ ⊤ := by intro top; simp [top] at value
  let n := (ν (j a)).untop finite
  have integer_value : (n : WithTop ℤ) = ν (j a) := WithTop.coe_untop _ _
  rw [← integer_value, ← WithTop.coe_add] at value
  have integers := WithTop.coe_injective value
  have order : n = -e * ((QuadraticAlgebra.norm a).natDegree : ℤ) := by
    nlinarith
  rw [← integer_value, order]

/-- The principal relation uses the full finite divisor degree,
computed by actual factorization on the smooth odd curve. -/
theorem odd_principal_boundary_degree
    {k L : Type*} [Field k] [IsAlgClosed k] [Field L]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (smooth : ∀ u v : k, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (ν : AddValuation L (WithTop ℤ)) (j : doubleCover P →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → ν (j (scalar P a)) = 0)
    (e : ℤ) (positive : 0 < e)
    (abscissa : ν (j (xcoord P)) = ((-2 * e : ℤ) : WithTop ℤ))
    (ordinate : ν (j (ycoord P)) = ((-5 * e : ℤ) : WithTop ℤ))
    (a : doubleCover P) (nonzero : a ≠ 0) :
    ν (j a) =
      ((-e * ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})).card : ℤ) : ℤ) :
        WithTop ℤ) := by
  rw [smooth_finite_zeros_eq_norm_degree P smooth a nonzero]
  exact odd_regular_function_pole P ν j coefficients e positive abscissa ordinate a nonzero

#print axioms odd_star_preserves_pole
#print axioms odd_regular_function_pole
#print axioms odd_principal_boundary_degree

end
end BealCM.FiveFibre.ProjectiveCorrespondence
