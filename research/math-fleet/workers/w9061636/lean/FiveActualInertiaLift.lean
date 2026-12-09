import FiveCoefficientFractionAction
import FiveGaloisResidueCorrection

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section

/-- The integral lift is obtained from the actual Galois restriction
map over the original base order. Residue correction then preserves the
specified coefficient action and gives an automorphism of the same
finite Galois support field. -/
theorem corrected_integral_inertia_lift (R K S F E B : Type*)
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [Algebra R S] [Algebra.IsIntegral R S]
    [Field F] [Algebra S F] [IsFractionRing S F]
    [Algebra R F] [IsScalarTower R S F]
    [Algebra K F] [IsScalarTower R K F]
    [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    [FiniteDimensional K E] [IsGalois K E]
    [Algebra R E] [IsScalarTower R K E]
    [Algebra S E] [IsScalarTower S F E]
    [CommRing B] [IsDomain B] [IsLocalRing B] [IsIntegrallyClosed B]
    [Algebra S B] [Algebra B E] [IsScalarTower S B E]
    [IsFractionRing B E] [IsIntegralClosure B S E]
    [Algebra R B] [IsScalarTower R S B] [IsScalarTower R B E]
    (P : Ideal S) [(IsLocalRing.maximalIdeal B).LiesOver P]
    {n : ℕ} [NeZero n] (residue : (S ⧸ P) ≃+* ZMod n)
    (τ : S ≃+* S)
    (fixed : ∀ r : R, τ (algebraMap R S r) = algebraMap R S r) :
    ∃ ρ : E ≃ₐ[K] E, ∃ ρB : B ≃+* B,
      (∀ b : B, ρ (algebraMap B E b) = algebraMap B E (ρB b)) ∧
      (∀ s : S, ρB (algebraMap S B s) = algebraMap S B (τ s)) ∧
      (∀ b : B, Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) (ρB b) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b) ∧
      ∃ d : ℕ, 0 < d ∧ ρ ^ d = 1 := by
  haveI : Algebra.IsIntegral S B := IsIntegralClosure.isIntegral_algebra S E
  haveI : Algebra.IsIntegral R B := Algebra.IsIntegral.trans S
  haveI : IsIntegralClosure B R E := IsIntegralClosure.of_isIntegrallyClosed B R E
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite K F E
  haveI : IsGalois F E := IsGalois.tower_top_of_isGalois K F E
  obtain ⟨σF, on_coefficients⟩ :=
    coefficient_fraction_automorphism (R := R) (K := K) (F := F) τ fixed
  let σE : E ≃ₐ[K] E := σF.liftNormal E
  let σB : B ≃+* B := (galRestrict R K E B σE).toRingEquiv
  have integral_lift (b : B) :
      σE (algebraMap B E b) = algebraMap B E (σB b) :=
    (algebraMap_galRestrict_apply R σE b).symm
  have restriction (s : S) :
      σB (algebraMap S B s) = algebraMap S B (τ s) := by
    apply IsFractionRing.injective B E
    calc
      algebraMap B E (σB (algebraMap S B s)) =
          σE (algebraMap B E (algebraMap S B s)) := (integral_lift _).symm
      _ = σE (algebraMap F E (algebraMap S F s)) := by
        rw [← IsScalarTower.algebraMap_apply S B E,
          IsScalarTower.algebraMap_apply S F E]
      _ = algebraMap F E (σF (algebraMap S F s)) :=
        AlgEquiv.liftNormal_commutes σF E _
      _ = algebraMap F E (algebraMap S F (τ s)) :=
        congrArg (algebraMap F E) (on_coefficients s)
      _ = algebraMap B E (algebraMap S B (τ s)) := by
        rw [← IsScalarTower.algebraMap_apply S F E,
          IsScalarTower.algebraMap_apply S B E]
  obtain ⟨ρ, ρB, on_integral, on_order, on_residue⟩ :=
    FiveGaloisResidueCorrection.exists_corrected_galois_lift S F E B P K
      residue σB τ restriction σE integral_lift
  letI : Fintype (E ≃ₐ[K] E) := Fintype.ofFinite _
  exact ⟨ρ, ρB, on_integral, on_order, on_residue, Fintype.card (E ≃ₐ[K] E),
    Fintype.card_pos, pow_card_eq_one ρ⟩

#print axioms corrected_integral_inertia_lift
end
end BealCM.FiveFibre.InertiaSupport
