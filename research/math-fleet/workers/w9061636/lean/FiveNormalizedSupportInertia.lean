import FiveCompleteInertiaLift
import FiveNormalizedInertiaAction

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section

/-- A normalized coefficient order supplies all base-change towers for
the actual finite-support inertia lift. Its restriction is specified on
the original radical order, so the registered coordinate identities can
be applied directly. -/
theorem normalized_support_inertia_lift (R A K F E : Type*)
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [IsDomain A] [Algebra R A] [Module.Finite R A]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra R F] [IsScalarTower R A F]
    [Algebra K F] [IsScalarTower R K F]
    (S : Subalgebra A F) [IsDiscreteValuationRing S] [IsFractionRing S F]
    [Module.Finite A S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]
    [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    [FiniteDimensional K E] [IsGalois K E]
    {n : ℕ} [NeZero n] (residue : (S ⧸ IsLocalRing.maximalIdeal S) ≃+* ZMod n)
    (σ : A ≃+* A) (τ : S ≃+* S)
    (original_base : ∀ r, σ (algebraMap R A r) = algebraMap R A r)
    (on_order : ∀ a, τ (algebraMap A S a) = algebraMap A S (σ a)) :
    letI : Algebra S E := ((algebraMap F E).comp (algebraMap S F)).toAlgebra
    let B := integralClosure S E
    ∃ dvr : IsDiscreteValuationRing B, letI := dvr
      IsFractionRing B E ∧ IsAdicComplete (IsLocalRing.maximalIdeal B) B ∧
      ∃ ρ : E ≃ₐ[K] E, ∃ ρB : B ≃+* B,
        (∀ b : B, ρ (algebraMap B E b) = algebraMap B E (ρB b)) ∧
        (∀ a : A, ρB (algebraMap S B (algebraMap A S a)) =
          algebraMap S B (algebraMap A S (σ a))) ∧
        (∀ b : B, Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) (ρB b) =
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b) ∧
        ∃ d : ℕ, 0 < d ∧ ρ ^ d = 1 := by
  letI : Algebra R S := ((algebraMap A S).comp (algebraMap R A)).toAlgebra
  haveI : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R S F := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R F r =
      algebraMap S F (algebraMap A S (algebraMap R A r))
    rw [← IsScalarTower.algebraMap_apply A S F, ← IsScalarTower.algebraMap_apply R A F]
  haveI : Module.Finite R S := Module.Finite.trans A S
  letI : Algebra R E := ((algebraMap F E).comp (algebraMap R F)).toAlgebra
  haveI : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap F E (algebraMap R F r) = algebraMap K E (algebraMap R K r)
    rw [IsScalarTower.algebraMap_apply R K F, ← IsScalarTower.algebraMap_apply K F E]
  letI : Algebra S E := ((algebraMap F E).comp (algebraMap S F)).toAlgebra
  haveI : IsScalarTower S F E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R S E := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap F E (algebraMap R F r) =
      algebraMap F E (algebraMap S F (algebraMap R S r))
    exact congrArg (algebraMap F E) (IsScalarTower.algebraMap_apply R S F r)
  have fixed (r : R) : τ (algebraMap R S r) = algebraMap R S r := by
    change τ (algebraMap A S (algebraMap R A r)) =
      algebraMap A S (algebraMap R A r)
    rw [on_order, original_base]
  obtain ⟨dvr, fraction, complete, ρ, ρB, integral, restriction, reduction, d, positive, order⟩ :=
    complete_integral_inertia_lift R K S F E residue τ fixed
  refine ⟨dvr, fraction, complete, ρ, ρB, integral, ?_, reduction, d, positive, order⟩
  intro a
  rw [restriction, on_order]

#print axioms normalized_support_inertia_lift
end
end BealCM.FiveFibre.InertiaSupport
