import FiveFiniteExtensionComplete
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Perfect

open Polynomial
namespace BealCM.FiveFibre.Normalization
noncomputable section

/-- A monic polynomial that splits in an extension field already splits
in the actual integral closure of its coefficient ring. -/
theorem integral_closure_splits {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    (P : R[X]) (monic : P.Monic) (split : (P.map (algebraMap R L)).Splits) :
    (P.map (algebraMap R (integralClosure R L))).Splits := by
  let C := integralClosure R L
  let f := algebraMap C L
  have injective : Function.Injective f := Subtype.val_injective
  have composite : f.comp (algebraMap R C) = algebraMap R L := rfl
  have mapped : (P.map (algebraMap R C)).map f = P.map (algebraMap R L) := by
    rw [Polynomial.map_map, composite]
  apply Splits.of_splits_map_of_injective injective (by rw [mapped]; exact split)
  intro a member
  rw [mapped] at member
  have root := (mem_roots (monic.map (algebraMap R L)).ne_zero).mp member
  have integral : IsIntegral R a := ⟨P, monic, by simpa only [IsRoot.def, eval_map] using root⟩
  exact ⟨⟨a, integral⟩, rfl⟩

/-- The finite splitting field of any monic polynomial over the fraction
field of a complete characteristic-zero DVR has a complete DVR of
integral coefficients in which that polynomial splits. -/
theorem finite_complete_splitting_order (R K : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (P : R[X]) (monic : P.Monic) :
    let L := (P.map (algebraMap R K)).SplittingField
    letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
    let C := integralClosure R L
    ∃ dvr : IsDiscreteValuationRing C, letI := dvr
      IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧
      Module.Finite R C ∧ (P.map (algebraMap R C)).Splits := by
  let L := (P.map (algebraMap R K)).SplittingField
  letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  haveI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure R L
  obtain ⟨dvr, fraction, complete, finite⟩ := finite_extension_complete_order R K L
  refine ⟨dvr, fraction, complete, finite, ?_⟩
  apply integral_closure_splits P monic
  have split := SplittingField.splits (P.map (algebraMap R K))
  simpa only [Polynomial.map_map] using split

#print axioms integral_closure_splits
#print axioms finite_complete_splitting_order
end
end BealCM.FiveFibre.Normalization
