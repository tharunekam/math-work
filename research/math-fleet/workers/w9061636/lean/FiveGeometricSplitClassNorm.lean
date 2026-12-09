import FiveSplitFibreClassNorm
import FiveGeometricPrimeNorm
import FivePointProductPairs

open Polynomial
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

variable {k S L : Type*} [Field k] [IsAlgClosed k]
    [CommRing S] [IsDedekindDomain S]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    [Algebra k S] [Algebra (doubleCover P) S]
    [IsScalarTower k (doubleCover P) S]
    [Module.Finite (doubleCover P) S] [Module.IsTorsionFree (doubleCover P) S]
    [PerfectField (FractionRing (doubleCover P))]

/-- The genuine norm on ideal classes sends an actual geometric
evaluation prime to its specified finite point class. -/
theorem geometric_evaluation_prime_class_norm
    (I : (Ideal S)⁰)
    (evaluation : S →+* k) (surjective : Function.Surjective evaluation)
    (kernel : I.val = RingHom.ker evaluation)
    (u v : k) (point : v ^ 2 = P.eval u)
    (compatible : evaluation.comp (algebraMap (doubleCover P) S) =
      evalPoint P u v point) :
    classNorm (doubleCover P) S (ClassGroup.mk0 I) =
      ClassGroup.mk0
        ⟨pointIdeal P u v, mem_nonZeroDivisors_iff_ne_zero.mpr (point_ideal_nonzero P u v)⟩ := by
  rw [classNorm_integral]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change Ideal.relNorm (doubleCover P) I.val = pointIdeal P u v
  rw [kernel]
  exact geometric_evaluation_norm P evaluation surjective u v point compatible

variable [Field L] [Algebra S L] [IsFractionRing S L]

/-- A complete split point factorization pushes to the two actual
second-projection point classes, retaining the precise infinity norm. -/
theorem geometric_split_point_class_norm
    (I H : (FractionalIdeal S⁰ L)ˣ)
    (e₀ e₁ : S →+* k)
    (surjective₀ : Function.Surjective e₀) (surjective₁ : Function.Surjective e₁)
    (u₀ v₀ u₁ v₁ : k)
    (point₀ : v₀ ^ 2 = P.eval u₀) (point₁ : v₁ ^ 2 = P.eval u₁)
    (projection₀ : e₀.comp (algebraMap (doubleCover P) S) = evalPoint P u₀ v₀ point₀)
    (projection₁ : e₁.comp (algebraMap (doubleCover P) S) = evalPoint P u₁ v₁ point₁)
    (factorization : (I : FractionalIdeal S⁰ L) =
      (RingHom.ker e₀ : FractionalIdeal S⁰ L) *
        (RingHom.ker e₁ : FractionalIdeal S⁰ L) * (H : FractionalIdeal S⁰ L)⁻¹) :
    classNorm (doubleCover P) S (ClassGroup.mk L I) =
      ClassGroup.mk0
        ⟨pointIdeal P u₀ v₀, mem_nonZeroDivisors_iff_ne_zero.mpr (point_ideal_nonzero P u₀ v₀)⟩ *
      ClassGroup.mk0
        ⟨pointIdeal P u₁ v₁, mem_nonZeroDivisors_iff_ne_zero.mpr (point_ideal_nonzero P u₁ v₁)⟩ *
        (classNorm (doubleCover P) S (ClassGroup.mk L H))⁻¹ := by
  have nonzero₀ : RingHom.ker e₀ ≠ ⊥ := by
    intro zero
    apply I.ne_zero
    rw [factorization, zero]
    simp
  have nonzero₁ : RingHom.ker e₁ ≠ ⊥ := by
    intro zero
    apply I.ne_zero
    rw [factorization, zero]
    simp
  let p₀ : (Ideal S)⁰ :=
    ⟨RingHom.ker e₀, mem_nonZeroDivisors_iff_ne_zero.mpr nonzero₀⟩
  let p₁ : (Ideal S)⁰ :=
    ⟨RingHom.ker e₁, mem_nonZeroDivisors_iff_ne_zero.mpr nonzero₁⟩
  have norm₀ := geometric_evaluation_prime_class_norm P p₀ e₀ surjective₀ rfl
    u₀ v₀ point₀ projection₀
  have norm₁ := geometric_evaluation_prime_class_norm P p₁ e₁ surjective₁ rfl
    u₁ v₁ point₁ projection₁
  rw [classNorm_integral] at norm₀ norm₁
  simpa only [norm₀, norm₁] using
    split_fractional_class_norm (R := doubleCover P) I H p₀ p₁ factorization

#print axioms geometric_evaluation_prime_class_norm
#print axioms geometric_split_point_class_norm

end
end BealCM.FiveFibre.ProjectiveCorrespondence
