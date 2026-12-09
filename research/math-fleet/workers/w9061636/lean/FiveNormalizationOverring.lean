import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

namespace BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

variable {A T L : Type*} [CommRing A] [CommRing T] [CommRing L]
    [Algebra A L] [Algebra T L]

/-- Once the target coordinate ring maps into the source-local
normalization, every element of its actual normalization does too. -/
theorem integral_of_regular_projection
    (target : T →+* integralClosure A L)
    (compatible : (integralClosure A L).val.toRingHom.comp target = algebraMap T L)
    {z : L} (integral : IsIntegral T z) :
    IsIntegral A z := by
  let : Algebra T (integralClosure A L) := target.toAlgebra
  have : IsScalarTower T (integralClosure A L) L :=
    IsScalarTower.of_algebraMap_eq fun t => (RingHom.congr_fun compatible t).symm
  have local_integral : IsIntegral (integralClosure A L) z :=
    integral.tower_top
  exact isIntegral_trans (R := A) (A := integralClosure A L) z local_integral

/-- Inclusion of the actual target normalization into the source-local
normalization, with both rings embedded in the original ambient ring. -/
def normalizationOverringMap
    (target : T →+* integralClosure A L)
    (compatible : (integralClosure A L).val.toRingHom.comp target = algebraMap T L) :
    integralClosure T L →+* integralClosure A L where
  toFun z := ⟨z, integral_of_regular_projection target compatible z.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem normalization_overring_map_injective
    (target : T →+* integralClosure A L)
    (compatible : (integralClosure A L).val.toRingHom.comp target = algebraMap T L) :
    Function.Injective (normalizationOverringMap target compatible) := by
  intro x y equal
  apply Subtype.ext
  exact congrArg (fun z : integralClosure A L => (z : L)) equal

theorem normalization_overring_map_algebraMap
    (target : T →+* integralClosure A L)
    (compatible : (integralClosure A L).val.toRingHom.comp target = algebraMap T L) :
    (normalizationOverringMap target compatible).comp
      (algebraMap T (integralClosure T L)) = target := by
  apply RingHom.ext
  intro t
  apply Subtype.ext
  exact (RingHom.congr_fun compatible t).symm

/-- Surjective target-point evaluation remains surjective after
restricting an actual local normalization evaluation. -/
theorem normalization_overring_evaluation_surjective
    {k : Type*} [CommRing k]
    (target : T →+* integralClosure A L)
    (compatible : (integralClosure A L).val.toRingHom.comp target = algebraMap T L)
    (evaluation : integralClosure A L →+* k) (point : T →+* k)
    (projection : evaluation.comp target = point)
    (surjective : Function.Surjective point) :
    Function.Surjective (evaluation.comp (normalizationOverringMap target compatible)) := by
  have square :
      (evaluation.comp (normalizationOverringMap target compatible)).comp
        (algebraMap T (integralClosure T L)) = point := by
    rw [RingHom.comp_assoc, normalization_overring_map_algebraMap, projection]
  intro z
  obtain ⟨t, value⟩ := surjective z
  refine ⟨algebraMap T (integralClosure T L) t, ?_⟩
  exact (RingHom.congr_fun square t).trans value

#print axioms integral_of_regular_projection
#print axioms normalizationOverringMap
#print axioms normalization_overring_map_injective
#print axioms normalization_overring_map_algebraMap
#print axioms normalization_overring_evaluation_surjective

end
end BealCM.FiveFibre.ProjectiveCorrespondence
