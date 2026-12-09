import FiveActualFibreNorm

open Polynomial IsDedekindDomain

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

/-- The actual inclusion of the target normalization into the
source-local normalization gives the compatible ambient scalar tower. -/
theorem normalization_overring_scalar_tower
    {A T L : Type*} [CommRing A] [CommRing T] [CommRing L]
    [Algebra A L] [Algebra T L]
    (target : T →+* integralClosure A L)
    (compatible : (integralClosure A L).val.toRingHom.comp target = algebraMap T L) :
    letI : Algebra (integralClosure T L) (integralClosure A L) :=
      (normalizationOverringMap target compatible).toAlgebra
    IsScalarTower (integralClosure T L) (integralClosure A L) L := by
  letI : Algebra (integralClosure T L) (integralClosure A L) :=
    (normalizationOverringMap target compatible).toAlgebra
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- Every genuine local-normalization evaluation whose second
projection is a finite curve point produces nonzero primes in both
actual normalizations. Their contraction is the exact restricted
evaluation kernel. -/
theorem normalization_overring_evaluation_primes
    {A k L : Type*} [CommRing A] [Field k] [Field L]
    [Algebra A L] (P : k[X]) [Algebra (doubleCover P) L]
    (injective : Function.Injective (algebraMap (doubleCover P) L))
    (target : doubleCover P →+* integralClosure A L)
    (compatible : (integralClosure A L).val.toRingHom.comp target =
      algebraMap (doubleCover P) L)
    (evaluation : integralClosure A L →+* k)
    (u v : k) (point : v ^ 2 = P.eval u)
    (projection : evaluation.comp target = evalPoint P u v point) :
    ∃ q : HeightOneSpectrum (integralClosure A L),
      ∃ p : HeightOneSpectrum (integralClosure (doubleCover P) L),
        q.asIdeal = RingHom.ker evaluation ∧
        p.asIdeal = RingHom.ker
          (evaluation.comp (normalizationOverringMap target compatible)) ∧
        q.asIdeal.comap (normalizationOverringMap target compatible) = p.asIdeal := by
  let T := doubleCover P
  let C := integralClosure T L
  let D := integralClosure A L
  let inclusion := normalizationOverringMap target compatible
  let restricted := evaluation.comp inclusion
  have point_surjective : Function.Surjective (evalPoint P u v point) := by
    intro c
    exact ⟨scalar P c, by simp [evalPoint, scalar]⟩
  have evaluation_surjective : Function.Surjective evaluation := by
    intro c
    obtain ⟨a, value⟩ := point_surjective c
    exact ⟨target a, (RingHom.congr_fun projection a).trans value⟩
  have restricted_surjective : Function.Surjective restricted :=
    normalization_overring_evaluation_surjective target compatible evaluation
      (evalPoint P u v point) projection point_surjective
  have local_maximal : (RingHom.ker evaluation).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective evaluation evaluation_surjective
  have global_maximal : (RingHom.ker restricted).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective restricted restricted_surjective
  let a : T := xcoord P - scalar P u
  have nonzero : a ≠ 0 := by
    intro zero
    have polynomial := congrArg QuadraticAlgebra.re zero
    exact X_sub_C_ne_zero u (by simpa [a, xcoord, scalar] using polynomial)
  have vanishes : evalPoint P u v point a = 0 := by
    simp [a, evalPoint, xcoord, scalar]
  have ambient_nonzero : algebraMap T L a ≠ 0 := by
    intro zero
    exact nonzero (injective (by simpa only [_root_.map_zero] using zero))
  have local_nonzero : target a ≠ 0 := by
    intro zero
    apply ambient_nonzero
    rw [← RingHom.congr_fun compatible a]
    change algebraMap D L (target a) = 0
    rw [zero, _root_.map_zero]
  have local_member : target a ∈ RingHom.ker evaluation := by
    change evaluation (target a) = 0
    exact (RingHom.congr_fun projection a).trans vanishes
  have local_kernel_nonzero : RingHom.ker evaluation ≠ ⊥ := by
    intro zero
    exact local_nonzero (by simpa only [zero, Ideal.mem_bot] using local_member)
  have global_nonzero : algebraMap T C a ≠ 0 := by
    intro zero
    apply ambient_nonzero
    have image := congrArg (algebraMap C L) zero
    simpa only [← IsScalarTower.algebraMap_apply T C L, _root_.map_zero] using image
  have global_member : algebraMap T C a ∈ RingHom.ker restricted := by
    change evaluation (inclusion (algebraMap T C a)) = 0
    have base_value := RingHom.congr_fun
      (normalization_overring_map_algebraMap target compatible) a
    change inclusion (algebraMap T C a) = target a at base_value
    rw [base_value]
    exact (RingHom.congr_fun projection a).trans vanishes
  have global_kernel_nonzero : RingHom.ker restricted ≠ ⊥ := by
    intro zero
    exact global_nonzero (by simpa only [zero, Ideal.mem_bot] using global_member)
  refine ⟨⟨RingHom.ker evaluation, local_maximal.isPrime, local_kernel_nonzero⟩,
    ⟨RingHom.ker restricted, global_maximal.isPrime, global_kernel_nonzero⟩,
    rfl, rfl, ?_⟩
  rfl

#print axioms normalization_overring_scalar_tower
#print axioms normalization_overring_evaluation_primes

end
end BealCM.FiveFibre.ProjectiveCorrespondence
