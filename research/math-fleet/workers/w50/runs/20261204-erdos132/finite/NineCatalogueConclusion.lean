import FourColourEncoding
import ProfileGeometry
import NineLookup
import NineCatalogueEmbedding
import NineTenReduction

namespace Erdos132.NineCatalogueConclusion

open Erdos132.PlanarGram Erdos132.PatternRestriction
open Erdos132.Coverage Erdos132.Coverage.Catalogue
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- A complete profile join supplies both the nine-site frequency bound
and the vertex degrees needed for the ten-site deletion argument. -/
theorem few (roots : ProfileGeometry.RootCoverage) (join : ProfileGeometry.JoinCoverage)
    (exclude : ∀ i : Id, ReducedExcluded.excluded i = true → ¬Realizable (packed (sites i) (codes i)))
    (A : Finset Plane) (size : A.card = 9) (spectrum : (NineTenReduction.spectrum A).card ≤ 4) :
    3 ≤ (rareDistances A).card ∧ (NineTenReduction.spectrum A).card = 4 ∧
      ((∀ u ∈ NineTenReduction.spectrum A, pairMultiplicity A u ≤ 11) →
        ∀ z ∈ A, ∀ u ∈ NineTenReduction.spectrum A, (A.filter (fun w => dist z w = u)).card = 2) := by
  classical
  let p : Fin 9 ≃ A := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  obtain ⟨d, x, inject, edge⟩ := FourColourEncoding.encode A p spectrum
  have actual : Realizable d :=
    ⟨fun i => (p i).val, x, Subtype.val_injective.comp p.injective, inject, edge⟩
  obtain ⟨i, _, nine, ⟨e⟩⟩ := ProfileGeometry.nine roots join exclude d actual
  have code : codes i = NineCatalogueCounts.code (NineLookup.which i) := NineLookup.code_of i nine
  rw [code] at e
  exact NineCatalogueGeometry.from_retained_embedding A p (NineLookup.which i) d x inject edge e spectrum

theorem nine_sites (roots : ProfileGeometry.RootCoverage) (join : ProfileGeometry.JoinCoverage)
    (exclude : ∀ i : Id, ReducedExcluded.excluded i = true → ¬Realizable (packed (sites i) (codes i)))
    (A : Finset Plane) (size : A.card = 9) : 2 ≤ (rareDistances A).card := by
  apply NineTenReduction.nine_of_four_colour_cases A size
  intro spectrum
  exact (by decide : 2 ≤ 3).trans (few roots join exclude A size spectrum).1

end Erdos132.NineCatalogueConclusion

#print axioms Erdos132.NineCatalogueConclusion.few
#print axioms Erdos132.NineCatalogueConclusion.nine_sites
