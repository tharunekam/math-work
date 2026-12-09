import Mathlib

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section

/-- A concrete finite normal closure of the entire point-coordinate
field is Galois in characteristic zero. -/
theorem finite_galois_support {K L : Type*}
    [Field K] [CharZero K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    let Ω := AlgebraicClosure L
    letI : Algebra K Ω := ((algebraMap L Ω).comp (algebraMap K L)).toAlgebra
    letI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq' rfl
    let E := IntermediateField.normalClosure K L Ω
    FiniteDimensional K E ∧ IsGalois K E := by
  let Ω := AlgebraicClosure L
  letI : Algebra K Ω := ((algebraMap L Ω).comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsAlgClosure K Ω := IsAlgClosure.ofAlgebraic K L Ω
  exact ⟨inferInstance, inferInstance⟩

/-- The normal closure of a finite point-coordinate field is a concrete
finite Galois support field. Every coefficient-field automorphism lifts
to an automorphism of this same finite field. Its finite order is
derived from the actual finite Galois group. -/
theorem finite_galois_support_with_lift {K F L : Type*}
    [Field K] [CharZero K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    [FiniteDimensional K L] (σ : F ≃ₐ[K] F) :
    let Ω := AlgebraicClosure L
    letI : Algebra K Ω := ((algebraMap L Ω).comp (algebraMap K L)).toAlgebra
    letI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq' rfl
    let E := IntermediateField.normalClosure K L Ω
    FiniteDimensional K E ∧ IsGalois K E ∧
      ∃ ρ : E ≃ₐ[K] E,
        (∀ x : F, ρ (algebraMap L E (algebraMap F L x)) =
          algebraMap L E (algebraMap F L (σ x))) ∧
        ∃ n : ℕ, 0 < n ∧ ρ ^ n = 1 := by
  let Ω := AlgebraicClosure L
  letI : Algebra K Ω := ((algebraMap L Ω).comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq' rfl
  let E := IntermediateField.normalClosure K L Ω
  obtain ⟨finite, galois⟩ := finite_galois_support (K := K) (L := L)
  haveI : FiniteDimensional K E := finite
  haveI : IsGalois K E := galois
  let embedding : F →ₐ[K] E :=
    (IsScalarTower.toAlgHom K L E).comp (IsScalarTower.toAlgHom K F L)
  letI : Algebra F E := embedding.toRingHom.toAlgebra
  haveI : IsScalarTower K F E :=
    IsScalarTower.of_algebraMap_eq (fun x => (embedding.commutes x).symm)
  let ρ : E ≃ₐ[K] E := σ.liftNormal E
  letI : Fintype (E ≃ₐ[K] E) := Fintype.ofFinite _
  refine ⟨inferInstance, inferInstance, ρ, ?_, Fintype.card (E ≃ₐ[K] E),
    Fintype.card_pos, pow_card_eq_one ρ⟩
  intro x
  change ρ (algebraMap F E x) = algebraMap F E (σ x)
  exact AlgEquiv.liftNormal_commutes σ E x

#print axioms finite_galois_support
#print axioms finite_galois_support_with_lift
end
end BealCM.FiveFibre.InertiaSupport
