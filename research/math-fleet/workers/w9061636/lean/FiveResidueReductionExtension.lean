import FiveFiniteResidueSupport
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section

/-- A local reduction into an algebraically closed field extends across a finite local algebra. -/
theorem extend_finite_local_reduction
    {C D Ω : Type*} [CommRing C] [IsLocalRing C]
    [CommRing D] [IsLocalRing D] [Algebra C D]
    [IsLocalHom (algebraMap C D)] [Module.Finite C D]
    [Field Ω] [IsAlgClosed Ω]
    (reduction : C →+* Ω) [IsLocalHom reduction] :
    ∃ extended : D →+* Ω, IsLocalHom extended ∧
      extended.comp (algebraMap C D) = reduction := by
  let residue_embedding : IsLocalRing.ResidueField C →+* Ω :=
    IsLocalRing.ResidueField.lift reduction
  let : Algebra (IsLocalRing.ResidueField C) Ω := residue_embedding.toAlgebra
  let embedding : IsLocalRing.ResidueField D →ₐ[IsLocalRing.ResidueField C] Ω :=
    IsAlgClosed.lift
  let extended : D →+* Ω := embedding.toRingHom.comp (IsLocalRing.residue D)
  refine ⟨extended, inferInstance, ?_⟩
  ext coefficient
  change embedding (IsLocalRing.residue D (algebraMap C D coefficient)) =
    reduction coefficient
  rw [← IsLocalRing.ResidueField.algebraMap_residue, embedding.commutes]
  exact IsLocalRing.ResidueField.lift_residue_apply reduction coefficient

/-- Every coefficient already realized by a reduction survives the compatible finite enlargement. -/
theorem extend_finite_local_reduction_with_coefficients
    {C D Ω : Type*} [CommRing C] [IsLocalRing C]
    [CommRing D] [IsLocalRing D] [Algebra C D]
    [IsLocalHom (algebraMap C D)] [Module.Finite C D]
    [Field Ω] [IsAlgClosed Ω]
    (reduction : C →+* Ω) [IsLocalHom reduction]
    (coefficients : Finset Ω)
    (realized : ∀ coefficient ∈ coefficients, ∃ lift : C, reduction lift = coefficient) :
    ∃ extended : D →+* Ω, IsLocalHom extended ∧
      extended.comp (algebraMap C D) = reduction ∧
      ∀ coefficient ∈ coefficients, ∃ lift : D, extended lift = coefficient := by
  obtain ⟨extended, is_local, compatible⟩ := extend_finite_local_reduction (D := D) reduction
  refine ⟨extended, is_local, compatible, ?_⟩
  intro coefficient member
  obtain ⟨lift, equal⟩ := realized coefficient member
  refine ⟨algebraMap C D lift, ?_⟩
  exact (DFunLike.congr_fun compatible lift).trans equal

/-- An actual finite integral closure receives the previous integral order,
and its reduction extends the previous reduction into the same algebraic closure. -/
theorem integral_order_reduction_extension
    {R C D L Ω : Type*}
    [CommRing R] [CommRing C] [IsLocalRing C] [CommRing D] [IsLocalRing D]
    [Field L] [Algebra R C] [Algebra R D] [Algebra R L]
    [Algebra C L] [Algebra D L]
    [IsScalarTower R C L] [IsScalarTower R D L]
    [Algebra.IsIntegral R C] [IsIntegralClosure D R L] [Module.Finite R D]
    [Field Ω] [IsAlgClosed Ω]
    (injective : Function.Injective (algebraMap C L))
    (reduction : C →+* Ω) [IsLocalHom reduction]
    (coefficients : Finset Ω)
    (realized : ∀ coefficient ∈ coefficients, ∃ lift : C, reduction lift = coefficient) :
    ∃ inclusion : C →ₐ[R] D, Function.Injective inclusion ∧
      (∀ coefficient : C, algebraMap D L (inclusion coefficient) =
        algebraMap C L coefficient) ∧
      ∃ extended : D →+* Ω, IsLocalHom extended ∧
        extended.comp inclusion.toRingHom = reduction ∧
        ∀ coefficient ∈ coefficients, ∃ lift : D, extended lift = coefficient := by
  let inclusion : C →ₐ[R] D := IsIntegralClosure.lift R D L
  have in_field (coefficient : C) :
      algebraMap D L (inclusion coefficient) = algebraMap C L coefficient :=
    IsIntegralClosure.algebraMap_lift R D L coefficient
  have inclusion_injective : Function.Injective inclusion := by
    intro first second equal
    apply injective
    rw [← in_field first, ← in_field second, equal]
  let : Algebra C D := inclusion.toRingHom.toAlgebra
  have : IsScalarTower R C D :=
    IsScalarTower.of_algebraMap_eq (fun x => (inclusion.commutes x).symm)
  have : Module.Finite C D := Module.Finite.of_restrictScalars_finite R C D
  have : FaithfulSMul C D :=
    (faithfulSMul_iff_algebraMap_injective C D).mpr inclusion_injective
  obtain ⟨extended, is_local, compatible, coefficients_realized⟩ :=
    extend_finite_local_reduction_with_coefficients (D := D) reduction coefficients realized
  exact ⟨inclusion, inclusion_injective, in_field,
    extended, is_local, compatible, coefficients_realized⟩

#print axioms extend_finite_local_reduction
#print axioms extend_finite_local_reduction_with_coefficients
#print axioms integral_order_reduction_extension

end
end BealCM.FiveFibre.InertiaSupport
