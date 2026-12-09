import FiveCorrectedPullbackAction
import FiveProjectiveClassPullback
import FiveFractionalClassAction
import FiveClassNormEquivariance

open Polynomial
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence

open IntegralTower GeometricOdd
noncomputable section

variable {k : Type*} [Field k] [IsAlgClosed k]
variable (P : k[X]) [IsDedekindDomain (doubleCover P)]
variable {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
variable (coefficientMap : k →+* R) (degree : P.natDegree = 5)
    (smooth : ∀ u v : k, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ c, j (scalar P c) = algebraMap R L (coefficientMap c))
variable (alpha : doubleCover P ≃+* doubleCover P) (sigma : k ≃+* k)
    (beta : R ≃+* R) (Gamma : L ≃+* L)
    (field_square : ∀ r, Gamma (algebraMap R L r) = algebraMap R L (beta r))
    (projection : ∀ z, Gamma (j z) = j (alpha z))
    (coefficient_action : ∀ c, alpha (scalar P c) = scalar P (sigma c))
variable (a b d : k) (nonzeroB : b ≠ 0) (nonzeroD : d ≠ 0)
    (abscissa : alpha (xcoord P) = scalar P a + scalar P b * xcoord P)
    (ordinate : alpha (ycoord P) = scalar P d * ycoord P)

/-- The complete projective pullback commutes with the actual
class-group actions induced by the two semilinear coordinate rings. -/
theorem projective_class_pullback_semilinear (D : ClassGroup (doubleCover P)) :
    classEquiv beta
        (projectiveClassPullback P coefficientMap degree smooth j injective coefficients D) =
      projectiveClassPullback P coefficientMap degree smooth j injective coefficients
        (classEquiv alpha D) := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective D
  change classEquiv beta
      (projectiveClassPullback P coefficientMap degree smooth j injective coefficients
        (ClassGroup.mk0 I)) =
    projectiveClassPullback P coefficientMap degree smooth j injective coefficients
      (classMap alpha.toRingHom alpha.injective (ClassGroup.mk0 I))
  rw [projective_class_pullback_integral, classMap_integral,
    projective_class_pullback_integral]
  change classEquiv beta
      (ClassGroup.mk L (correctedIdealPullback (R := R) P j injective I)) =
    ClassGroup.mk L
      (correctedIdealPullback (R := R) P j injective (integralIdealAction alpha I))
  rw [classEquiv_mk_fractional]
  apply congrArg (ClassGroup.mk L)
  exact corrected_ideal_pullback_semilinear P coefficientMap j injective coefficients
    alpha sigma beta Gamma field_square projection coefficient_action a b d
    nonzeroB nonzeroD abscissa ordinate I

/-- Complete pullback followed by the genuine finite class norm is
equivariant once both actual projection squares commute. -/
theorem projective_class_correspondence_semilinear
    [Algebra (doubleCover P) R] [Module.Finite (doubleCover P) R]
    [Module.IsTorsionFree (doubleCover P) R]
    (second_projection : ∀ z,
      beta (algebraMap (doubleCover P) R z) =
        algebraMap (doubleCover P) R (alpha z))
    (D : ClassGroup (doubleCover P)) :
    projectiveClassCorrespondence P coefficientMap degree smooth j injective coefficients
        (classEquiv alpha D) =
      classEquiv alpha
        (projectiveClassCorrespondence P coefficientMap degree smooth j injective coefficients D) := by
  change classNorm (doubleCover P) R
      (projectiveClassPullback P coefficientMap degree smooth j injective coefficients
        (classEquiv alpha D)) =
    classEquiv alpha
      (classNorm (doubleCover P) R
        (projectiveClassPullback P coefficientMap degree smooth j injective coefficients D))
  rw [← projective_class_pullback_semilinear P coefficientMap degree smooth j injective
    coefficients alpha sigma beta Gamma field_square projection coefficient_action
    a b d nonzeroB nonzeroD abscissa ordinate]
  exact class_norm_semilinear alpha beta second_projection
    (projectiveClassPullback P coefficientMap degree smooth j injective coefficients D)

#print axioms projective_class_pullback_semilinear
#print axioms projective_class_correspondence_semilinear

end
end BealCM.FiveFibre.ProjectiveCorrespondence
