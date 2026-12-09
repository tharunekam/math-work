import FiveGenericOddPoints
import FiveRealCorrespondenceNorm
import Mathlib.RingTheory.Localization.FractionRing

open Polynomial

namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd

section CoordinateAlgebra
variable {K : Type*} [Field K]

theorem generic_abscissa_nonzero (P : K[X]) : xcoord P ≠ 0 := by
  intro zero
  have coefficient := congrArg QuadraticAlgebra.re zero
  simp [xcoord] at coefficient

/-- The ordinate coefficient of the norm factor is nonzero in the
actual rank-two quadratic coordinate algebra. -/
theorem generic_norm_factor_nonzero [CharZero K] (P : K[X]) (A r : K)
    (square_root : r ^ 2 = 5) :
    denominatorNormFactor (scalar P A) (scalar P r) (xcoord P) (ycoord P) ≠ 0 := by
  have root_ne_one : r ≠ 1 := by
    intro one
    rw [one] at square_root
    norm_num at square_root
  have coefficient_nonzero : (3 : K) * (r - 1) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr root_ne_one)
  intro zero
  have imaginary := congrArg QuadraticAlgebra.im zero
  have constant := congrArg (fun Q : K[X] => Q.coeff 0) imaginary
  have impossible : (3 : K) * (r - 1) = 0 := by
    simpa [denominatorNormFactor, scalar, xcoord, ycoord, pow_succ,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] using constant
  exact coefficient_nonzero impossible

end CoordinateAlgebra

section EmbeddedFunctionField
variable {K F : Type*} [Field K] [CharZero K] [Field F]

theorem embedded_norm_factor_nonzero (P : K[X]) (j : doubleCover P →+* F)
    (injective : Function.Injective j) (A r : K) (square_root : r ^ 2 = 5) :
    denominatorNormFactor (j (scalar P A)) (j (scalar P r))
      (j (xcoord P)) (j (ycoord P)) ≠ 0 := by
  intro zero
  apply generic_norm_factor_nonzero P A r square_root
  apply injective
  simpa [denominatorNormFactor, _root_.map_ofNat] using zero

/-- Every root of the actual quadratic correspondence has nonzero
second-projection denominator in an embedded generic function field. -/
theorem generic_projection_denominator_nonzero (P : K[X]) (j : doubleCover P →+* F)
    (injective : Function.Injective j) (A r : K) (square_root : r ^ 2 = 5)
    (z : F)
    (relation : correspondence (j (scalar P A)) (j (scalar P r))
      (j (xcoord P)) (j (ycoord P)) z = 0) :
    ordinateDenominator (j (scalar P A)) (j (scalar P r))
      (j (xcoord P)) (j (ycoord P)) z ≠ 0 := by
  let coefficients := j.comp (scalar P)
  have two : (2 : F) ≠ 0 := by
    intro zero
    have image : coefficients (2 : K) = coefficients 0 := by
      simpa only [_root_.map_ofNat, _root_.map_zero] using zero
    have impossible : (2 : K) = 0 := coefficients.injective image
    norm_num at impossible
  have root_image : (j (scalar P r)) ^ 2 = 5 := by
    simpa only [coefficients, RingHom.comp_apply, _root_.map_pow, _root_.map_ofNat] using
      congrArg coefficients square_root
  have abscissa_nonzero : j (xcoord P) ≠ 0 := by
    intro zero
    apply generic_abscissa_nonzero P
    apply injective
    simpa only [_root_.map_zero] using zero
  exact denominator_nonzero_of_norm
    (j (scalar P A)) (j (scalar P r)) (j (xcoord P)) (j (ycoord P)) z
    two root_image relation abscissa_nonzero
    (embedded_norm_factor_nonzero P j injective A r square_root)

/-- A constant cannot be a root of the generic quadratic correspondence. -/
theorem generic_correspondence_no_constant_root (P : K[X])
    (A r z : K) (square_root : r ^ 2 = 5) :
    correspondence (scalar P A) (scalar P r) (xcoord P) (ycoord P) (scalar P z) ≠ 0 := by
  have root_ne_one : r ≠ 1 := by
    intro one
    rw [one] at square_root
    norm_num at square_root
  intro zero
  have imaginary := congrArg QuadraticAlgebra.im zero
  have linear := congrArg (fun Q : K[X] => Q.coeff 1) imaginary
  have one_coefficient : (1 : K[X]).coeff 1 = 0 := by
    change (C (1 : K)).coeff 1 = 0
    simp
  have impossible : r - 1 = 0 := by
    simpa [correspondence, scalar, xcoord, ycoord, pow_succ,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, one_coefficient] using linear
  exact root_ne_one (sub_eq_zero.mp impossible)

end EmbeddedFunctionField

#print axioms generic_abscissa_nonzero
#print axioms generic_norm_factor_nonzero
#print axioms embedded_norm_factor_nonzero
#print axioms generic_projection_denominator_nonzero
#print axioms generic_correspondence_no_constant_root

end BealCM.RealCorrespondence
