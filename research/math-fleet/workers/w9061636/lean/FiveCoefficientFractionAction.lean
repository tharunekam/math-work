import Mathlib

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section

/-- An integral coefficient automorphism fixing the original base ring
extends to a coefficient-field automorphism over the base fraction
field. The agreement on every integral coefficient is retained. -/
theorem coefficient_fraction_automorphism {R K S F : Type*}
    [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [IsDomain S] [Field F] [Algebra S F] [IsFractionRing S F]
    [Algebra R S] [Algebra R F] [IsScalarTower R S F]
    [Algebra K F] [IsScalarTower R K F]
    (τ : S ≃+* S)
    (fixed : ∀ r : R, τ (algebraMap R S r) = algebraMap R S r) :
    ∃ σ : F ≃ₐ[K] F, ∀ s : S,
      σ (algebraMap S F s) = algebraMap S F (τ s) := by
  let σ : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv (K := F) (L := F) τ
  have on_order (s : S) : σ (algebraMap S F s) = algebraMap S F (τ s) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap τ s
  have on_base (r : R) : σ (algebraMap R F r) = algebraMap R F r := by
    calc
      σ (algebraMap R F r) = σ (algebraMap S F (algebraMap R S r)) :=
        congrArg σ (IsScalarTower.algebraMap_apply R S F r)
      _ = algebraMap S F (τ (algebraMap R S r)) := on_order _
      _ = algebraMap S F (algebraMap R S r) := congrArg (algebraMap S F) (fixed r)
      _ = algebraMap R F r := (IsScalarTower.algebraMap_apply R S F r).symm
  have on_field (x : K) : σ (algebraMap K F x) = algebraMap K F x := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R x
    simp only [map_div₀, ← IsScalarTower.algebraMap_apply R K F, on_base]
  exact ⟨{ toRingEquiv := σ, commutes' := on_field }, on_order⟩

#print axioms coefficient_fraction_automorphism
end
end BealCM.FiveFibre.InertiaSupport
