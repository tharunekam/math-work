import FiveRealCorrespondencePolynomials
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum

open Polynomial

namespace BealCM.RealCorrespondence

section PolynomialIdentities
variable {R : Type*} [CommRing R]

def reverseOrdinateCoefficient (r s z : R) : R :=
  (r - 1) * s - (r + 1) * z

def reverseConstant (A r s z : R) : R :=
  4 * s ^ 2 * z ^ 2 + (r - 3) * s ^ 3 * z + (r + 5) * A * z +
    (r - 1) * s ^ 4 + (3 * r + 5) * A * s

/-- The degree-six relation for the original abscissa over the second
projection's abscissa. -/
def reverseValue (A B r z s : R) : R :=
  (24 - 8 * r) * z * s ^ 6 +
    ((-40 + 24 * r) * A + (-24 + 8 * r) * z ^ 3) * s ^ 4 +
    (80 * A * z + 16 * z ^ 4) * s ^ 3 +
    ((-40 + 8 * r) * A * z ^ 2 + (-72 + 24 * r) * B) * s ^ 2 +
    ((40 + 40 * r) * A ^ 2 + (40 + 8 * r) * A * z ^ 3 + 96 * B * z) * s +
    ((120 + 40 * r) * A ^ 2 * z + (-72 - 24 * r) * B * z ^ 2)

private def reverseRootMultiplier (A B s z : R) : R :=
  (s ^ 3 * z + A * z + s ^ 4 + 3 * A * s) ^ 2 -
    (s - z) ^ 2 * freyValue A B s

/-- Exact elimination of the original ordinate, including the factor
at the vertical boundary of the affine correspondence. -/
theorem reverse_polynomial_certificate (A B r s v z : R) :
    s * reverseValue A B r z s =
      (reverseConstant A r s z - reverseOrdinateCoefficient r s z * v) *
        correspondence A r s v z +
      reverseOrdinateCoefficient r s z ^ 2 * (v ^ 2 - freyValue A B s) -
      reverseRootMultiplier A B s z * (r ^ 2 - 5) := by
  dsimp [reverseValue, reverseConstant, reverseOrdinateCoefficient,
    correspondence, reverseRootMultiplier, freyValue]
  ring

theorem reverse_correspondence_root [IsDomain R] (A B r s v z : R)
    (square_root : r ^ 2 = 5)
    (point : v ^ 2 = freyValue A B s)
    (relation : correspondence A r s v z = 0)
    (abscissa_nonzero : s ≠ 0) :
    reverseValue A B r z s = 0 := by
  have zero : s * reverseValue A B r z s = 0 := by
    simpa only [relation, point, square_root, sub_self, mul_zero,
      add_zero, sub_zero] using reverse_polynomial_certificate A B r s v z
  exact (mul_eq_zero.mp zero).resolve_left abscissa_nonzero

noncomputable def reversePolynomial (A B r z : R) : R[X] :=
  C ((24 - 8 * r) * z) * X ^ 6 +
    C ((-40 + 24 * r) * A + (-24 + 8 * r) * z ^ 3) * X ^ 4 +
    C (80 * A * z + 16 * z ^ 4) * X ^ 3 +
    C ((-40 + 8 * r) * A * z ^ 2 + (-72 + 24 * r) * B) * X ^ 2 +
    C ((40 + 40 * r) * A ^ 2 + (40 + 8 * r) * A * z ^ 3 + 96 * B * z) * X +
    C ((120 + 40 * r) * A ^ 2 * z + (-72 - 24 * r) * B * z ^ 2)

theorem reverse_polynomial_coeff_six (A B r z : R) :
    (reversePolynomial A B r z).coeff 6 = (24 - 8 * r) * z := by
  simp only [reversePolynomial, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem reverse_polynomial_aeval
    {S : Type*} [CommRing S] [Algebra R S] (A B r z : R) (s : S) :
    aeval s (reversePolynomial A B r z) =
      reverseValue (algebraMap R S A) (algebraMap R S B)
        (algebraMap R S r) (algebraMap R S z) s := by
  simp [reversePolynomial, reverseValue, map_ofNat]

end PolynomialIdentities

section FieldIdentities
variable {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]

theorem reverse_polynomial_degree (A B r z : K)
    (square_root : r ^ 2 = 5) (second_abscissa_nonzero : z ≠ 0) :
    (reversePolynomial A B r z).natDegree = 6 := by
  have leading_factor : (24 : K) - 8 * r ≠ 0 := by
    intro zero
    have impossible : (32 : K) = 0 := by
      linear_combination 8 * square_root + (r + 3) * zero
    norm_num at impossible
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · dsimp [reversePolynomial]
    compute_degree
  · rw [reverse_polynomial_coeff_six]
    exact mul_ne_zero leading_factor second_abscissa_nonzero

/-- The original abscissa is algebraic over every coefficient field
containing the second abscissa and the correspondence parameters. -/
theorem correspondence_first_abscissa_isAlgebraic
    (A B r z : K) (s v : L)
    (square_root : r ^ 2 = 5) (second_abscissa_nonzero : z ≠ 0)
    (point : v ^ 2 = freyValue (algebraMap K L A) (algebraMap K L B) s)
    (relation : correspondence (algebraMap K L A) (algebraMap K L r)
      s v (algebraMap K L z) = 0)
    (abscissa_nonzero : s ≠ 0) :
    IsAlgebraic K s := by
  have nonzero : reversePolynomial A B r z ≠ 0 := by
    intro zero
    have degree := reverse_polynomial_degree A B r z
      square_root second_abscissa_nonzero
    rw [zero] at degree
    norm_num at degree
  refine ⟨reversePolynomial A B r z, nonzero, ?_⟩
  rw [reverse_polynomial_aeval]
  exact reverse_correspondence_root _ _ _ s v _
    (by simpa only [map_pow, map_ofNat] using
      congrArg (algebraMap K L) square_root)
    point relation abscissa_nonzero

end FieldIdentities

#print axioms reverse_polynomial_certificate
#print axioms reverse_correspondence_root
#print axioms reverse_polynomial_coeff_six
#print axioms reverse_polynomial_aeval
#print axioms reverse_polynomial_degree
#print axioms correspondence_first_abscissa_isAlgebraic

end BealCM.RealCorrespondence
