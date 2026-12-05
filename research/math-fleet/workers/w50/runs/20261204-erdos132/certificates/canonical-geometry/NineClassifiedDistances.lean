import TenCatalogueConclusion

namespace Erdos132.NineClassifiedDistances

open Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.Coverage
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- The frequency and incidence conclusions for a nine-point set with at most
four distances follow from its four-colour graph classification alone. -/
theorem few (classify : TenDeletionGeometry.NineClassification)
    (A : Finset Plane) (size : A.card = 9) (spectrum : (NineTenReduction.spectrum A).card ≤ 4) :
    3 ≤ (rareDistances A).card ∧ (NineTenReduction.spectrum A).card = 4 ∧
      ((∀ u ∈ NineTenReduction.spectrum A, pairMultiplicity A u ≤ 11) →
        ∀ z ∈ A, ∀ u ∈ NineTenReduction.spectrum A, (A.filter (fun w => dist z w = u)).card = 2) := by
  classical
  obtain ⟨p, x, d, inject, edge, _⟩ :=
    PaletteEncoding.exists_encoding A size (by decide : 0 < 4) spectrum
  have actual : Realizable d :=
    ⟨fun i => (p i).val, x, Subtype.val_injective.comp p.injective, inject, edge⟩
  obtain ⟨m, ⟨e⟩⟩ := classify d actual
  have models : ∀ k : Fin 4, NineLookup.modelCode k = NineCatalogueCounts.code k := by decide
  have embedding : Embedding (packed 9 (NineCatalogueCounts.code m)) d := by
    simpa only [TenDeletionTransport.Model, models] using e
  exact NineCatalogueGeometry.from_retained_embedding A p m d x inject edge embedding spectrum

theorem nine (classify : TenDeletionGeometry.NineClassification) (A : Finset Plane)
    (size : A.card = 9) : 2 ≤ (rareDistances A).card := by
  apply NineTenReduction.nine_of_four_colour_cases A size
  intro small
  exact (by decide : 2 ≤ 3).trans (few classify A size small).1

/-- The upper bound of eleven on each non-diameter multiplicity in the
exceptional case makes the degree-two clause of the nine-point result apply. -/
theorem ten (classify : TenDeletionGeometry.NineClassification) (A : Finset Plane)
    (size : A.card = 10) :
    5 ≤ (NineTenReduction.spectrum A).card ∧ 2 ≤ (rareDistances A).card := by
  have five := TenCatalogueConclusion.five_distances classify A size
  refine ⟨five, NineTenReduction.ten_of_four_colour_cases A size five ?_⟩
  intro B sz small
  exact (few classify B sz small).2

theorem nine_and_ten (classify : TenDeletionGeometry.NineClassification) :
    (∀ A : Finset Plane, A.card = 9 → 2 ≤ (rareDistances A).card) ∧
    (∀ A : Finset Plane, A.card = 10 → 5 ≤ (NineTenReduction.spectrum A).card ∧
      2 ≤ (rareDistances A).card) :=
  ⟨nine classify, ten classify⟩

end Erdos132.NineClassifiedDistances

#print axioms Erdos132.NineClassifiedDistances.few
#print axioms Erdos132.NineClassifiedDistances.nine
#print axioms Erdos132.NineClassifiedDistances.ten
#print axioms Erdos132.NineClassifiedDistances.nine_and_ten
