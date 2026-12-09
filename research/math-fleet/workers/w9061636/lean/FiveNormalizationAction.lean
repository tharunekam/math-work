import FiveFiniteCorrespondenceNormalization
import FiveClassNormEquivariance
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

namespace BealCM.RealCorrespondence

open BealCM.FiveFibre
noncomputable section

/-- A semilinear field automorphism preserves the actual integral
closure whenever it preserves the base coordinate ring. -/
def normalizationAction
    {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    (alpha : R ≃+* R) (Gamma : L ≃+* L)
    (square : ∀ r, Gamma (algebraMap R L r) = algebraMap R L (alpha r)) :
    integralClosure R L ≃+* integralClosure R L := by
  have forward :
      (algebraMap R L).comp alpha.toRingHom =
        Gamma.toRingHom.comp (algebraMap R L) := by
    apply RingHom.ext
    intro r
    exact (square r).symm
  have inverse :
      (algebraMap R L).comp alpha.symm.toRingHom =
        Gamma.symm.toRingHom.comp (algebraMap R L) := by
    apply RingHom.ext
    intro r
    apply Gamma.injective
    change Gamma (algebraMap R L (alpha.symm r)) =
      Gamma (Gamma.symm (algebraMap R L r))
    rw [square, alpha.apply_symm_apply, Gamma.apply_symm_apply]
  exact
    { toFun := fun z => ⟨Gamma z,
        IsIntegral.map_of_comp_eq alpha.toRingHom Gamma.toRingHom forward z.property⟩
      invFun := fun z => ⟨Gamma.symm z,
        IsIntegral.map_of_comp_eq alpha.symm.toRingHom Gamma.symm.toRingHom inverse
          z.property⟩
      left_inv := fun z => Subtype.ext (Gamma.symm_apply_apply z)
      right_inv := fun z => Subtype.ext (Gamma.apply_symm_apply z)
      map_mul' := fun z w => Subtype.ext (map_mul Gamma z w)
      map_add' := fun z w => Subtype.ext (map_add Gamma z w) }

theorem normalization_action_apply
    {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    (alpha : R ≃+* R) (Gamma : L ≃+* L)
    (square : ∀ r, Gamma (algebraMap R L r) = algebraMap R L (alpha r))
    (z : integralClosure R L) :
    algebraMap (integralClosure R L) L (normalizationAction alpha Gamma square z) =
      Gamma (algebraMap (integralClosure R L) L z) := rfl

theorem normalization_action_coefficients
    {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    (alpha : R ≃+* R) (Gamma : L ≃+* L)
    (square : ∀ r, Gamma (algebraMap R L r) = algebraMap R L (alpha r))
    (r : R) :
    normalizationAction alpha Gamma square
        (algebraMap R (integralClosure R L) r) =
      algebraMap R (integralClosure R L) (alpha r) := by
  apply Subtype.ext
  exact square r

/-- The norm of the concrete normalization has the required
semilinear class-group square. -/
theorem normalization_class_norm_semilinear
    {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L]
    [IsDedekindDomain (integralClosure R L)]
    [Module.Finite R (integralClosure R L)]
    [Module.IsTorsionFree R (integralClosure R L)]
    (alpha : R ≃+* R) (Gamma : L ≃+* L)
    (square : ∀ r, Gamma (algebraMap R L r) = algebraMap R L (alpha r))
    (D : ClassGroup (integralClosure R L)) :
    classNorm R (integralClosure R L)
        (classEquiv (normalizationAction alpha Gamma square) D) =
      classEquiv alpha (classNorm R (integralClosure R L) D) :=
  class_norm_semilinear alpha (normalizationAction alpha Gamma square)
    (normalization_action_coefficients alpha Gamma square) D

#print axioms normalizationAction
#print axioms normalization_action_apply
#print axioms normalization_action_coefficients
#print axioms normalization_class_norm_semilinear

end
end BealCM.RealCorrespondence
