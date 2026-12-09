import FiveRealCorrespondencePolynomials
import FivePolynomialSquareGap
import Mathlib.Tactic.ComputeDegree

open Polynomial

namespace BealCM.RealCorrespondence

section Identities
variable {R : Type*} [CommRing R]

def correspondenceDiscriminant (A r s v : R) : R :=
  (-(r + 1) * v + (r - 3) * s ^ 3 + (r + 5) * A) ^ 2 -
    16 * s ^ 2 * ((r - 1) * s * v + (r - 1) * s ^ 4 + (3 * r + 5) * A * s)

def discriminantConstant (A B r s : R) : R :=
  (36 - 20 * r) * s ^ 6 + (-40 - 24 * r) * A * s ^ 3 +
    (72 + 24 * r) * B * s + (60 + 20 * r) * A ^ 2

def discriminantOrdinate (A r s : R) : R :=
  (12 - 12 * r) * s ^ 3 - (20 + 12 * r) * A

def discriminantNormValue (A B r s : R) : R :=
  (2432 - 1152 * r) * s ^ 12 + (-7680 + 2560 * r) * A * s ^ 9 +
    (-9984 + 2304 * r) * B * s ^ 7 - 10240 * A ^ 2 * s ^ 6 +
    (-23040 - 7680 * r) * A * B * s ^ 4 +
    (-25600 - 10240 * r) * A ^ 3 * s ^ 3 +
    (8064 + 3456 * r) * B ^ 2 * s ^ 2

theorem correspondence_discriminant_components (A B r s v : R)
    (square_root : r ^ 2 = 5) (point : v ^ 2 = freyValue A B s) :
    correspondenceDiscriminant A r s v =
      discriminantConstant A B r s + discriminantOrdinate A r s * v := by
  dsimp [correspondenceDiscriminant, discriminantConstant, discriminantOrdinate]
  dsimp [freyValue] at point
  linear_combination (r + 1) ^ 2 * point +
    (s ^ 6 + 10 * A * s ^ 3 + 12 * B * s + 5 * A ^ 2 +
      (s ^ 3 + A) ^ 2 - 2 * (s ^ 3 + A) * v) * square_root

theorem correspondence_discriminant_norm_value (A B r s : R)
    (square_root : r ^ 2 = 5) :
    discriminantConstant A B r s ^ 2 -
      discriminantOrdinate A r s ^ 2 * freyValue A B s =
        discriminantNormValue A B r s := by
  dsimp [discriminantConstant, discriminantOrdinate, freyValue, discriminantNormValue]
  linear_combination
    ((-20 * s ^ 6 - 24 * A * s ^ 3 + 24 * B * s + 20 * A ^ 2) ^ 2 -
      (-12 * s ^ 3 - 12 * A) ^ 2 *
        (s ^ 6 + 10 * A * s ^ 3 + 12 * B * s + 5 * A ^ 2)) * square_root

end Identities

section Polynomials
variable {K : Type*} [Field K]

noncomputable def discriminantNormPolynomial (A B r : K) : K[X] :=
  C (2432 - 1152 * r) * X ^ 12 +
    C ((-7680 + 2560 * r) * A) * X ^ 9 +
    C ((-9984 + 2304 * r) * B) * X ^ 7 -
    C (10240 * A ^ 2) * X ^ 6 +
    C ((-23040 - 7680 * r) * A * B) * X ^ 4 +
    C ((-25600 - 10240 * r) * A ^ 3) * X ^ 3 +
    C ((8064 + 3456 * r) * B ^ 2) * X ^ 2

theorem correspondence_discriminant_norm_polynomial (A B r : K)
    (square_root : r ^ 2 = 5) :
    discriminantConstant (C A) (C B) (C r) X ^ 2 -
      discriminantOrdinate (C A) (C r) X ^ 2 * freyValue (C A) (C B) X =
        discriminantNormPolynomial A B r := by
  have polynomial_root : (C r : K[X]) ^ 2 = 5 := by
    rw [← map_pow, square_root, map_ofNat]
  simpa only [discriminantNormValue, discriminantNormPolynomial,
    map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using
      correspondence_discriminant_norm_value (C A) (C B) (C r) X polynomial_root

variable [CharZero K]

theorem discriminant_norm_extreme_coefficients (A B r : K)
    (square_root : r ^ 2 = 5) (parameter_nonzero : A ≠ 0) :
    (discriminantNormPolynomial A B r).coeff 12 ≠ 0 ∧
      (discriminantNormPolynomial A B r).coeff 3 ≠ 0 := by
  have first : 19 - 9 * r ≠ 0 := by
    intro zero
    have contradiction : (44 : K) = 0 := by
      linear_combination -81 * square_root - (19 + 9 * r) * zero
    norm_num at contradiction
  have second : 5 + 2 * r ≠ 0 := by
    intro zero
    have contradiction : (5 : K) = 0 := by
      linear_combination 4 * square_root + (5 - 2 * r) * zero
    norm_num at contradiction
  constructor
  · have coefficient : (discriminantNormPolynomial A B r).coeff 12 =
        128 * (19 - 9 * r) := by
      simp only [discriminantNormPolynomial, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow]
      norm_num
      ring
    rw [coefficient]
    exact mul_ne_zero (by norm_num) first
  · have coefficient : (discriminantNormPolynomial A B r).coeff 3 =
        (-5120) * (5 + 2 * r) * A ^ 3 := by
      simp only [discriminantNormPolynomial, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow]
      norm_num
      ring
    rw [coefficient]
    exact mul_ne_zero (mul_ne_zero (by norm_num) second) (pow_ne_zero 3 parameter_nonzero)

/-- The actual norm polynomial cannot be a square when the registered
Frey parameter is nonzero. Its coefficient pattern supplies the obstruction. -/
theorem correspondence_discriminant_norm_not_square (A B r : K)
    (square_root : r ^ 2 = 5) (parameter_nonzero : A ≠ 0)
    (q : K[X]) :
    q ^ 2 ≠ discriminantNormPolynomial A B r := by
  intro square
  obtain ⟨leading, third⟩ := discriminant_norm_extreme_coefficients
    A B r square_root parameter_nonzero
  have upper : (discriminantNormPolynomial A B r).natDegree ≤ 12 := by
    unfold discriminantNormPolynomial
    compute_degree
  have norm_degree : (discriminantNormPolynomial A B r).natDegree = 12 :=
    natDegree_eq_of_le_of_coeff_ne_zero upper leading
  have degree : q.natDegree = 6 := by
    have equality := congrArg Polynomial.natDegree square
    rw [natDegree_pow, norm_degree] at equality
    omega
  have zero0 : (q ^ 2).coeff 0 = 0 := by
    rw [square]
    simp only [discriminantNormPolynomial, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow]
    norm_num
  have zero11 : (q ^ 2).coeff 11 = 0 := by
    rw [square]
    simp only [discriminantNormPolynomial, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow]
    norm_num
  have zero10 : (q ^ 2).coeff 10 = 0 := by
    rw [square]
    simp only [discriminantNormPolynomial, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow]
    norm_num
  have zero8 : (q ^ 2).coeff 8 = 0 := by
    rw [square]
    simp only [discriminantNormPolynomial, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow]
    norm_num
  have zero3 := square_degree_six_coefficient_gap q degree zero0 zero11 zero10 zero8
  rw [square] at zero3
  exact third zero3

end Polynomials

#print axioms correspondence_discriminant_components
#print axioms correspondence_discriminant_norm_value
#print axioms correspondence_discriminant_norm_polynomial
#print axioms discriminant_norm_extreme_coefficients
#print axioms correspondence_discriminant_norm_not_square

end BealCM.RealCorrespondence
