import FiveFiniteExtensionComplete
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

open Polynomial

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section
open Normalization

/-- A residue-field power basis has a monic irreducible lift to the local domain. -/
theorem lift_residue_minpoly
    {B M : Type*} [CommRing B] [IsDomain B] [IsLocalRing B]
    [Field M] [Algebra (IsLocalRing.ResidueField B) M]
    (basis : PowerBasis (IsLocalRing.ResidueField B) M) :
    ∃ P : B[X], P.Monic ∧
      P.map (IsLocalRing.residue B) =
        minpoly (IsLocalRing.ResidueField B) basis.gen ∧ Irreducible P := by
  have monic := minpoly.monic basis.isIntegral_gen
  have lifts := Polynomial.mem_lifts_of_surjective
    (IsLocalRing.residue_surjective (R := B))
    (minpoly (IsLocalRing.ResidueField B) basis.gen)
  obtain ⟨P, reduction, _degree, lifted_monic⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic lifts monic
  refine ⟨P, lifted_monic, reduction, ?_⟩
  apply Polynomial.Monic.irreducible_of_irreducible_map
    (IsLocalRing.residue B) P lifted_monic
  rw [reduction]
  exact minpoly.irreducible basis.isIntegral_gen

/-- Reduction of an actual integral root realizes its entire residue-field power basis. -/
theorem residue_power_basis_embedding
    {B C M : Type*} [CommRing B] [IsLocalRing B]
    [CommRing C] [IsLocalRing C] [Algebra B C]
    [IsLocalHom (algebraMap B C)]
    [Field M] [Algebra (IsLocalRing.ResidueField B) M]
    (basis : PowerBasis (IsLocalRing.ResidueField B) M)
    (P : B[X])
    (reduction : P.map (IsLocalRing.residue B) =
      minpoly (IsLocalRing.ResidueField B) basis.gen)
    (root : C) (equation : aeval root P = 0) :
    Nonempty (M →ₐ[IsLocalRing.ResidueField B] IsLocalRing.ResidueField C) := by
  refine ⟨basis.lift (IsLocalRing.residue C root) ?_⟩
  rw [← reduction,
    ← Polynomial.map_aeval_eq_aeval_map
      (ψ := IsLocalRing.residue C) (φ := IsLocalRing.residue B) rfl,
    equation, map_zero]

/-- Lifting a residue minimal polynomial produces a finite complete coefficient extension
whose actual residue field contains the prescribed simple field extension. -/
theorem finite_residue_power_basis_lift
    {B E M : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field E] [CharZero E] [Algebra B E] [IsFractionRing B E]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [Field M] [Algebra (IsLocalRing.ResidueField B) M]
    (basis : PowerBasis (IsLocalRing.ResidueField B) M) :
    ∃ P : B[X], P.Monic ∧
      P.map (IsLocalRing.residue B) =
        minpoly (IsLocalRing.ResidueField B) basis.gen ∧
      ∃ irreducible_fraction : Irreducible (P.map (algebraMap B E)),
        letI : Fact (Irreducible (P.map (algebraMap B E))) := ⟨irreducible_fraction⟩
        let L := AdjoinRoot (P.map (algebraMap B E))
        let C := integralClosure B L
        ∃ dvr : IsDiscreteValuationRing C, letI := dvr
          ∃ faithful : FaithfulSMul B C, letI := faithful
            FiniteDimensional E L ∧ IsFractionRing C L ∧
            IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧ Module.Finite B C ∧
            Nonempty (M →ₐ[IsLocalRing.ResidueField B] IsLocalRing.ResidueField C) := by
  obtain ⟨P, monic, reduction, irreducible⟩ := lift_residue_minpoly basis
  have irreducible_fraction : Irreducible (P.map (algebraMap B E)) :=
    (monic.irreducible_iff_irreducible_map_fraction_map (K := E)).mp irreducible
  have : Fact (Irreducible (P.map (algebraMap B E))) := ⟨irreducible_fraction⟩
  let L := AdjoinRoot (P.map (algebraMap B E))
  let C := integralClosure B L
  have : FiniteDimensional E L :=
    (AdjoinRoot.powerBasis (monic.map (algebraMap B E)).ne_zero).finite
  have : Module.IsTorsionFree B L :=
    Module.IsTorsionFree.trans_faithfulSMul B E L
  obtain ⟨dvr, fraction, complete, finite⟩ := finite_extension_complete_order B E L
  have : IsDiscreteValuationRing C := dvr
  have : IsFractionRing C L := fraction
  have : Module.Finite B C := finite
  have : Module.IsTorsionFree B C := IsIntegralClosure.isTorsionFree B L
  have faithful : FaithfulSMul B C := inferInstance
  let theta : L := AdjoinRoot.root (P.map (algebraMap B E))
  have theta_equation : aeval theta P = 0 := by
    rw [AdjoinRoot.aeval_eq_of_algebra, AdjoinRoot.mk_self]
  have theta_integral : IsIntegral B theta := ⟨P, monic, theta_equation⟩
  let root : C := ⟨theta, theta_integral⟩
  have root_equation : aeval root P = 0 := by
    apply (integralClosure B L).val.injective
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    exact theta_equation
  exact ⟨P, monic, reduction, irreducible_fraction, dvr, faithful,
    inferInstance, fraction, complete, finite,
    residue_power_basis_embedding basis P reduction root root_equation⟩

/-- Every finite separable residue extension is realized in a finite complete coefficient order. -/
theorem finite_separable_residue_lift
    {B E M : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field E] [CharZero E] [Algebra B E] [IsFractionRing B E]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [Field M] [Algebra (IsLocalRing.ResidueField B) M]
    [FiniteDimensional (IsLocalRing.ResidueField B) M]
    [Algebra.IsSeparable (IsLocalRing.ResidueField B) M] :
    ∃ basis : PowerBasis (IsLocalRing.ResidueField B) M,
      ∃ P : B[X], P.Monic ∧
        P.map (IsLocalRing.residue B) =
          minpoly (IsLocalRing.ResidueField B) basis.gen ∧
        ∃ irreducible_fraction : Irreducible (P.map (algebraMap B E)),
          letI : Fact (Irreducible (P.map (algebraMap B E))) := ⟨irreducible_fraction⟩
          let L := AdjoinRoot (P.map (algebraMap B E))
          let C := integralClosure B L
          ∃ dvr : IsDiscreteValuationRing C, letI := dvr
            ∃ faithful : FaithfulSMul B C, letI := faithful
              FiniteDimensional E L ∧ IsFractionRing C L ∧
              IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧ Module.Finite B C ∧
              Nonempty (M →ₐ[IsLocalRing.ResidueField B] IsLocalRing.ResidueField C) := by
  let basis := Field.powerBasisOfFiniteOfSeparable (IsLocalRing.ResidueField B) M
  exact ⟨basis, finite_residue_power_basis_lift (E := E) basis⟩

#print axioms lift_residue_minpoly
#print axioms residue_power_basis_embedding
#print axioms finite_residue_power_basis_lift
#print axioms finite_separable_residue_lift

end
end BealCM.FiveFibre.InertiaSupport
