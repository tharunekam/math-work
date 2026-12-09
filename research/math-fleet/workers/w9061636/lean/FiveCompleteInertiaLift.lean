import FiveActualInertiaLift
import FiveFiniteExtensionComplete
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section
open Normalization

/-- The required local lift and its residue-trivial correction exist
on the concrete complete integral closure of the coefficient order.
Its local structure, fraction field and maximal-ideal contraction are
all derived from the finite Galois support field. -/
theorem complete_integral_inertia_lift (R K S F E : Type*)
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S]
    [Algebra R S] [Algebra.IsIntegral R S]
    [Field F] [Algebra S F] [IsFractionRing S F]
    [Algebra R F] [IsScalarTower R S F]
    [Algebra K F] [IsScalarTower R K F]
    [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    [FiniteDimensional K E] [IsGalois K E]
    [Algebra R E] [IsScalarTower R K E]
    [Algebra S E] [IsScalarTower S F E] [IsScalarTower R S E]
    {n : ℕ} [NeZero n] (residue : (S ⧸ IsLocalRing.maximalIdeal S) ≃+* ZMod n)
    (τ : S ≃+* S)
    (fixed : ∀ r : R, τ (algebraMap R S r) = algebraMap R S r) :
    let B := integralClosure S E
    ∃ dvr : IsDiscreteValuationRing B, letI := dvr
      IsFractionRing B E ∧ IsAdicComplete (IsLocalRing.maximalIdeal B) B ∧
      ∃ ρ : E ≃ₐ[K] E, ∃ ρB : B ≃+* B,
        (∀ b : B, ρ (algebraMap B E b) = algebraMap B E (ρB b)) ∧
        (∀ s : S, ρB (algebraMap S B s) = algebraMap S B (τ s)) ∧
        (∀ b : B, Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) (ρB b) =
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b) ∧
        ∃ d : ℕ, 0 < d ∧ ρ ^ d = 1 := by
  let B := integralClosure S E
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite K F E
  haveI : IsGalois F E := IsGalois.tower_top_of_isGalois K F E
  obtain ⟨dvr, fraction, complete, _⟩ := finite_extension_complete_order S F E
  haveI : IsDiscreteValuationRing B := dvr
  haveI : IsFractionRing B E := fraction
  letI : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  haveI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R B E := IsScalarTower.of_algebraMap_eq fun r =>
    (IsScalarTower.algebraMap_apply R S E r).trans
      (IsScalarTower.algebraMap_apply S B E (algebraMap R S r))
  have faithful : Function.Injective (algebraMap S B) := by
    intro a b equation
    apply IsFractionRing.injective S F
    apply (algebraMap F E).injective
    simpa only [← IsScalarTower.algebraMap_apply S F E,
      IsScalarTower.algebraMap_apply S B E] using
      congrArg (algebraMap B E) equation
  haveI : FaithfulSMul S B :=
    (faithfulSMul_iff_algebraMap_injective S B).mpr faithful
  haveI : IsLocalHom (algebraMap S B) := inferInstance
  haveI : (IsLocalRing.maximalIdeal B).LiesOver (IsLocalRing.maximalIdeal S) := inferInstance
  exact ⟨dvr, fraction, complete,
    corrected_integral_inertia_lift R K S F E B (IsLocalRing.maximalIdeal S)
      residue τ fixed⟩

#print axioms complete_integral_inertia_lift
end
end BealCM.FiveFibre.InertiaSupport
