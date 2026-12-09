import FiveCorrespondenceDiscriminant
import FiveFractionSquareNorm
import FiveRealCorrespondenceGeneric
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.RationalRoot

open Polynomial
open scoped nonZeroDivisors

namespace BealCM.RealCorrespondence
noncomputable section
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd

section CoordinateDiscriminant
variable {K : Type*} [Field K] [CharZero K]

def coordinateDiscriminant (P : K[X]) (A B r : K) : doubleCover P :=
  ⟨discriminantConstant (C A) (C B) (C r) X,
    discriminantOrdinate (C A) (C r) X⟩

omit [CharZero K] in
theorem coordinate_discriminant_norm (P : K[X]) (A B r : K)
    (model : P = freyValue (C A) (C B) X) (square_root : r ^ 2 = 5) :
    QuadraticAlgebra.norm (coordinateDiscriminant P A B r) =
      discriminantNormPolynomial A B r := by
  calc
    _ = discriminantConstant (C A) (C B) (C r) X ^ 2 -
        discriminantOrdinate (C A) (C r) X ^ 2 * P := by
      rw [QuadraticAlgebra.norm_def]
      dsimp only [coordinateDiscriminant]
      ring
    _ = discriminantNormPolynomial A B r := by
      rw [model]
      exact correspondence_discriminant_norm_polynomial A B r square_root

/-- The actual affine discriminant is the quadratic-coordinate element
whose norm has already been computed exactly. -/
theorem coordinate_discriminant_eq (P : K[X]) (A B r : K)
    (model : P = freyValue (C A) (C B) X) (square_root : r ^ 2 = 5) :
    correspondenceDiscriminant (scalar P A) (scalar P r) (xcoord P) (ycoord P) =
      coordinateDiscriminant P A B r := by
  let j := algebraMap K[X] (doubleCover P)
  have point : ycoord P ^ 2 =
      freyValue (scalar P A) (scalar P B) (xcoord P) := by
    calc
      ycoord P ^ 2 = j P := by
        change (QuadraticAlgebra.omega : doubleCover P) ^ 2 = _
        rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
        rfl
      _ = j (freyValue (C A) (C B) X) := congrArg j model
      _ = _ := by
        simp [j, freyValue, scalar, xcoord, _root_.map_ofNat]
  have root : scalar P r ^ 2 = 5 := by
    rw [← map_pow, square_root, map_ofNat]
  rw [correspondence_discriminant_components
    (scalar P A) (scalar P B) (scalar P r) (xcoord P) (ycoord P) root point]
  have constant :
      discriminantConstant (scalar P A) (scalar P B) (scalar P r) (xcoord P) =
        j (discriminantConstant (C A) (C B) (C r) X) := by
    simp [j, discriminantConstant, scalar, xcoord, _root_.map_ofNat]
  have ordinate :
      discriminantOrdinate (scalar P A) (scalar P r) (xcoord P) =
        j (discriminantOrdinate (C A) (C r) X) := by
    simp [j, discriminantOrdinate, scalar, xcoord, _root_.map_ofNat]
  rw [constant, ordinate]
  apply QuadraticAlgebra.ext <;>
    simp [j, coordinateDiscriminant, ycoord, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul]

/-- The discriminant is genuinely nonsquare in the Frey function field
for every nonzero registered parameter. -/
theorem function_field_discriminant_nonsquare
    (P : K[X]) [IsDomain (doubleCover P)] (A B r : K)
    (model : P = freyValue (C A) (C B) X)
    (square_root : r ^ 2 = 5) (parameter_nonzero : A ≠ 0)
    {F : Type*} [Field F] [Algebra (doubleCover P) F]
    [IsFractionRing (doubleCover P) F] (x : F) :
    x ^ 2 ≠ correspondenceDiscriminant
      (algebraMap (doubleCover P) F (scalar P A))
      (algebraMap (doubleCover P) F (scalar P r))
      (algebraMap (doubleCover P) F (xcoord P))
      (algebraMap (doubleCover P) F (ycoord P)) := by
  let j := algebraMap (doubleCover P) F
  have image :
      j (coordinateDiscriminant P A B r) =
        correspondenceDiscriminant (j (scalar P A)) (j (scalar P r))
          (j (xcoord P)) (j (ycoord P)) := by
    rw [← coordinate_discriminant_eq P A B r model square_root]
    simp [correspondenceDiscriminant, _root_.map_ofNat]
  intro square
  obtain ⟨q, norm_square⟩ := quadratic_fraction_square_norm P 0
    (coordinateDiscriminant P A B r) x (square.trans image.symm)
  rw [coordinate_discriminant_norm P A B r model square_root] at norm_square
  exact correspondence_discriminant_norm_not_square
    A B r square_root parameter_nonzero q norm_square

end CoordinateDiscriminant

/-- The root equation of a quadratic would make its discriminant
a square, so genuine nonsquareness proves irreducibility. -/
theorem quadratic_irreducible_of_discriminant_nonsquare
    {F : Type*} [Field F] (a b c : F) (leading : a ≠ 0)
    (nonsquare : ∀ x : F, x ^ 2 ≠ b ^ 2 - 4 * a * c) :
    Irreducible (C a * X ^ 2 + C b * X + C c) := by
  have degree : (C a * X ^ 2 + C b * X + C c).natDegree = 2 := by
    compute_degree <;> simp_all
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by simpa only [degree, Finset.mem_Icc] using
      (show 1 ≤ (2 : ℕ) ∧ 2 ≤ 3 by decide))
  intro x root
  have equation : a * x ^ 2 + b * x + c = 0 := by
    simpa [Polynomial.IsRoot] using root
  apply nonsquare (2 * a * x + b)
  linear_combination 4 * a * equation

/-- The actual degree-two correspondence over the Frey function field
is irreducible for the registered nonzero parameter. -/
theorem frey_function_correspondence_irreducible
    {K : Type*} [Field K] [CharZero K]
    (P : K[X]) [IsDomain (doubleCover P)] (A B r : K)
    (model : P = freyValue (C A) (C B) X)
    (square_root : r ^ 2 = 5) (parameter_nonzero : A ≠ 0)
    {F : Type*} [Field F] [Algebra (doubleCover P) F]
    [IsFractionRing (doubleCover P) F] :
    let j := algebraMap (doubleCover P) F
    let s := j (xcoord P)
    let v := j (ycoord P)
    let a := j (scalar P A)
    let root := j (scalar P r)
    Irreducible
      (C (4 * s ^ 2) * X ^ 2 +
        C (-(root + 1) * v + (root - 3) * s ^ 3 + (root + 5) * a) * X +
        C ((root - 1) * s * v + (root - 1) * s ^ 4 + (3 * root + 5) * a * s)) := by
  let j := algebraMap (doubleCover P) F
  let s := j (xcoord P)
  let v := j (ycoord P)
  let a := j (scalar P A)
  let root := j (scalar P r)
  have abscissa : s ≠ 0 := by
    intro zero
    apply generic_abscissa_nonzero P
    apply IsFractionRing.injective (doubleCover P) F
    simpa only [map_zero] using zero
  have four : (4 : F) ≠ 0 := by
    let constants := j.comp (scalar P)
    intro zero
    have equality : constants (4 : K) = constants 0 := by simpa only [map_ofNat, map_zero] using zero
    have impossible : (4 : K) = 0 := constants.injective equality
    norm_num at impossible
  apply quadratic_irreducible_of_discriminant_nonsquare _ _ _
    (mul_ne_zero four (pow_ne_zero 2 abscissa))
  intro x
  have discriminant :
      (-(root + 1) * v + (root - 3) * s ^ 3 + (root + 5) * a) ^ 2 -
        4 * (4 * s ^ 2) *
          ((root - 1) * s * v + (root - 1) * s ^ 4 + (3 * root + 5) * a * s) =
      correspondenceDiscriminant a root s v := by
    dsimp only [correspondenceDiscriminant]
    ring
  rw [discriminant]
  exact function_field_discriminant_nonsquare P A B r model square_root parameter_nonzero x

#print axioms coordinate_discriminant_norm
#print axioms coordinate_discriminant_eq
#print axioms function_field_discriminant_nonsquare
#print axioms quadratic_irreducible_of_discriminant_nonsquare
#print axioms frey_function_correspondence_irreducible

end
end BealCM.RealCorrespondence
