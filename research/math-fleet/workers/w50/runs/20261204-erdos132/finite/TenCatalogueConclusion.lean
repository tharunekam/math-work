import TenDeletionGeometry
import NineCatalogueConclusion

namespace Erdos132.TenCatalogueConclusion

open Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.Coverage Erdos132.Coverage.Catalogue
open OMA.S_erdos_132 (rareDistances)

abbrev Exclusions := ∀ i : Id, ReducedExcluded.excluded i = true → ¬Realizable (packed (sites i) (codes i))

theorem classification (roots : ProfileGeometry.RootCoverage) (join : ProfileGeometry.JoinCoverage)
    (exclude : Exclusions) : TenDeletionGeometry.NineClassification := by
  intro d realized
  obtain ⟨i, _, size, ⟨e⟩⟩ := ProfileGeometry.nine roots join exclude d realized
  refine ⟨NineLookup.which i, ⟨?_⟩⟩
  simpa only [TenDeletionTransport.Model, NineLookup.code_of i size] using e

/-- The nine-site classification forces five distinct Euclidean distances on ten sites. -/
theorem five_distances (classify : TenDeletionGeometry.NineClassification)
    (A : Finset Plane) (size : A.card = 10) : 5 ≤ (NineTenReduction.spectrum A).card := by
  by_contra! few
  obtain ⟨p, x, d, inject, edge, _⟩ :=
    PaletteEncoding.exists_encoding A size (by decide : 0 < 4) (by omega : (NineTenReduction.spectrum A).card ≤ 4)
  exact TenDeletionGeometry.no_realization classify d
    ⟨fun i => (p i).val, x, Subtype.val_injective.comp p.injective, inject, edge⟩

/-- At least two Euclidean distances are rare on ten sites, subject to the same
root coverage, nine-site join coverage, and exclusion hypotheses as the nine-site theorem. -/
theorem ten_sites (roots : ProfileGeometry.RootCoverage) (join : ProfileGeometry.JoinCoverage)
    (exclude : Exclusions) (A : Finset Plane) (size : A.card = 10) :
    2 ≤ (rareDistances A).card := by
  apply NineTenReduction.ten_of_four_colour_cases A size (five_distances (classification roots join exclude) A size)
  intro B sz few
  exact (NineCatalogueConclusion.few roots join exclude B sz few).2

end Erdos132.TenCatalogueConclusion

#print axioms Erdos132.TenCatalogueConclusion.classification
#print axioms Erdos132.TenCatalogueConclusion.five_distances
#print axioms Erdos132.TenCatalogueConclusion.ten_sites
