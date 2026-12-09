import FiveNormalizationOverring
import FiveGeometricPrimeNorm

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

variable {A k L : Type*} [CommRing A] [Field k] [IsAlgClosed k]
    [CommRing L] [Algebra A L]
    (P : k[X]) [Algebra (doubleCover P) L]
    [IsDedekindDomain (doubleCover P)]
    [IsDedekindDomain (integralClosure (doubleCover P) L)]
    [Algebra k (integralClosure (doubleCover P) L)]
    [IsScalarTower k (doubleCover P) (integralClosure (doubleCover P) L)]
    [Module.Finite (doubleCover P) (integralClosure (doubleCover P) L)]
    [Module.IsTorsionFree (doubleCover P) (integralClosure (doubleCover P) L)]
    [PerfectField (FractionRing (doubleCover P))]

/-- Restricting a genuine source-local normalization evaluation to the
actual target normalization and applying its genuine ideal norm gives
the target point ideal determined by the second projection. -/
theorem normalization_overring_point_norm
    (target : doubleCover P →+* integralClosure A L)
    (compatible : (integralClosure A L).val.toRingHom.comp target =
      algebraMap (doubleCover P) L)
    (evaluation : integralClosure A L →+* k)
    (u v : k) (point : v ^ 2 = P.eval u)
    (projection : evaluation.comp target = evalPoint P u v point) :
    Ideal.relNorm (doubleCover P)
      (RingHom.ker (evaluation.comp (normalizationOverringMap target compatible))) =
        pointIdeal P u v := by
  have point_surjective : Function.Surjective (evalPoint P u v point) := by
    intro z
    exact ⟨scalar P z, by simp [evalPoint, scalar]⟩
  have evaluation_surjective :=
    normalization_overring_evaluation_surjective target compatible evaluation
      (evalPoint P u v point) projection point_surjective
  have square :
      (evaluation.comp (normalizationOverringMap target compatible)).comp
        (algebraMap (doubleCover P) (integralClosure (doubleCover P) L)) =
          evalPoint P u v point := by
    rw [RingHom.comp_assoc, normalization_overring_map_algebraMap, projection]
  exact geometric_evaluation_norm P _ evaluation_surjective u v point square

/-- Both actual split-fibre evaluation primes push forward with
multiplicity one under the target normalization's relative norm. -/
theorem normalization_overring_two_point_norm
    (target : doubleCover P →+* integralClosure A L)
    (compatible : (integralClosure A L).val.toRingHom.comp target =
      algebraMap (doubleCover P) L)
    (e₀ e₁ : integralClosure A L →+* k)
    (u₀ v₀ u₁ v₁ : k)
    (point₀ : v₀ ^ 2 = P.eval u₀) (point₁ : v₁ ^ 2 = P.eval u₁)
    (projection₀ : e₀.comp target = evalPoint P u₀ v₀ point₀)
    (projection₁ : e₁.comp target = evalPoint P u₁ v₁ point₁) :
    Ideal.relNorm (doubleCover P)
      (RingHom.ker (e₀.comp (normalizationOverringMap target compatible)) *
        RingHom.ker (e₁.comp (normalizationOverringMap target compatible))) =
      pointIdeal P u₀ v₀ * pointIdeal P u₁ v₁ := by
  rw [_root_.map_mul,
    normalization_overring_point_norm P target compatible e₀ u₀ v₀ point₀ projection₀,
    normalization_overring_point_norm P target compatible e₁ u₁ v₁ point₁ projection₁]

#print axioms normalization_overring_point_norm
#print axioms normalization_overring_two_point_norm

end
end BealCM.FiveFibre.ProjectiveCorrespondence
