import FiveFiniteResidueLift
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section

/-- Finitely many algebraic coefficients lie in their actual finite intermediate field. -/
theorem finite_coefficient_field
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] (coefficients : Finset Ω) :
    FiniteDimensional k (IntermediateField.adjoin k (coefficients : Set Ω)) := by
  apply IntermediateField.finiteDimensional_adjoin
  intro coefficient _
  exact Algebra.IsIntegral.isIntegral coefficient

/-- An embedding of the finite coefficient field extends compatibly to an algebraic residue field. -/
theorem extend_coefficient_embedding
    {k Ω T : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [Field T] [Algebra k T] [Algebra.IsAlgebraic k T]
    (support : IntermediateField k Ω) (embedding : support →ₐ[k] T) :
    ∃ extension : T →ₐ[k] Ω, ∀ coefficient : support,
      extension (embedding coefficient) = (coefficient : Ω) := by
  let : Algebra support T := embedding.toRingHom.toAlgebra
  have : IsScalarTower k support T :=
    IsScalarTower.of_algebraMap_eq (fun x => (embedding.commutes x).symm)
  have : Algebra.IsAlgebraic support T := Algebra.IsAlgebraic.tower_top (K := k) support
  obtain ⟨extension, commutes⟩ :=
    IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := k) (L := support) (M := Ω) (E := T) support.val
  refine ⟨extension, ?_⟩
  intro coefficient
  exact DFunLike.congr_fun commutes coefficient

/-- The actual coefficient-ring reduction can realize every prescribed coefficient in one closure. -/
theorem reduction_realizes_finite_coefficients
    {B C Ω : Type*} [CommRing B] [IsLocalRing B]
    [CommRing C] [IsLocalRing C] [Algebra B C]
    [IsLocalHom (algebraMap B C)] [Module.Finite B C]
    [Field Ω] [Algebra (IsLocalRing.ResidueField B) Ω] [IsAlgClosed Ω]
    (coefficients : Finset Ω)
    (embedding :
      IntermediateField.adjoin (IsLocalRing.ResidueField B) (coefficients : Set Ω) →ₐ[
        IsLocalRing.ResidueField B] IsLocalRing.ResidueField C) :
    ∃ reduction : C →+* Ω, IsLocalHom reduction ∧
      (∀ coefficient : B, reduction (algebraMap B C coefficient) =
        algebraMap (IsLocalRing.ResidueField B) Ω (IsLocalRing.residue B coefficient)) ∧
      ∀ coefficient ∈ coefficients, ∃ lift : C, reduction lift = coefficient := by
  let support :=
    IntermediateField.adjoin (IsLocalRing.ResidueField B) (coefficients : Set Ω)
  obtain ⟨extension, compatible⟩ := extend_coefficient_embedding support embedding
  let reduction : C →+* Ω := extension.toRingHom.comp (IsLocalRing.residue C)
  refine ⟨reduction, inferInstance, ?_, ?_⟩
  · intro coefficient
    change extension (IsLocalRing.residue C (algebraMap B C coefficient)) =
      algebraMap (IsLocalRing.ResidueField B) Ω (IsLocalRing.residue B coefficient)
    rw [← IsLocalRing.ResidueField.algebraMap_residue, extension.commutes]
  · intro coefficient member
    let supported : support :=
      ⟨coefficient, IntermediateField.subset_adjoin _ _ member⟩
    obtain ⟨lift, equal⟩ :=
      IsLocalRing.residue_surjective (R := C) (embedding supported)
    refine ⟨lift, ?_⟩
    change extension (IsLocalRing.residue C lift) = coefficient
    rw [equal]
    exact compatible supported

/-- A finite collection of coefficients in the algebraic closure of the residue field
is realized by the actual reduction map of one finite complete coefficient extension. -/
theorem finite_coefficients_complete_lift
    {B E Ω : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field E] [CharZero E] [Algebra B E] [IsFractionRing B E]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [Finite (IsLocalRing.ResidueField B)]
    [Field Ω] [Algebra (IsLocalRing.ResidueField B) Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic (IsLocalRing.ResidueField B) Ω]
    (coefficients : Finset Ω) :
    ∃ P : Polynomial B, P.Monic ∧
      ∃ irreducible_fraction : Irreducible (P.map (algebraMap B E)),
        letI : Fact (Irreducible (P.map (algebraMap B E))) := ⟨irreducible_fraction⟩
        let L := AdjoinRoot (P.map (algebraMap B E))
        let C := integralClosure B L
        ∃ dvr : IsDiscreteValuationRing C, letI := dvr
          ∃ faithful : FaithfulSMul B C, letI := faithful
            FiniteDimensional E L ∧ IsFractionRing C L ∧
            IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧ Module.Finite B C ∧
            ∃ reduction : C →+* Ω, IsLocalHom reduction ∧
              (∀ coefficient : B, reduction (algebraMap B C coefficient) =
                algebraMap (IsLocalRing.ResidueField B) Ω
                  (IsLocalRing.residue B coefficient)) ∧
              ∀ coefficient ∈ coefficients, ∃ lift : C, reduction lift = coefficient := by
  let support :=
    IntermediateField.adjoin (IsLocalRing.ResidueField B) (coefficients : Set Ω)
  have : FiniteDimensional (IsLocalRing.ResidueField B) support :=
    finite_coefficient_field coefficients
  obtain ⟨_basis, P, monic, _reduction, irreducible_fraction, result⟩ :=
    finite_separable_residue_lift (B := B) (E := E) (M := support)
  have : Fact (Irreducible (P.map (algebraMap B E))) := ⟨irreducible_fraction⟩
  let L := AdjoinRoot (P.map (algebraMap B E))
  let C := integralClosure B L
  obtain ⟨dvr, result⟩ := result
  have : IsDiscreteValuationRing C := dvr
  obtain ⟨faithful, finite_extension, fraction, complete, finite, ⟨embedding⟩⟩ := result
  have : FaithfulSMul B C := faithful
  have : Module.Finite B C := finite
  exact ⟨P, monic, irreducible_fraction, dvr, faithful, finite_extension,
    fraction, complete, finite,
    reduction_realizes_finite_coefficients coefficients embedding⟩

#print axioms finite_coefficient_field
#print axioms extend_coefficient_embedding
#print axioms reduction_realizes_finite_coefficients
#print axioms finite_coefficients_complete_lift

end
end BealCM.FiveFibre.InertiaSupport
