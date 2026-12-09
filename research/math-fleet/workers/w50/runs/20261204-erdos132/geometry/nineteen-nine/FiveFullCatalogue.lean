import FiveCatalogueCoverage
import FiveCatalogueObstructions
import ColourWordNormalization
import PhysicalCatalogueTransport

namespace Erdos132.FiveFullCatalogue

open Erdos132.PlanarGram Erdos132.PatternRestriction
open Erdos132.PhysicalCatalogueTransport
open Erdos132.FiveFullCatalogueData Erdos132.FiveCatalogueCoverage
open scoped Classical

theorem classified (pattern : Colouring 5 6) (actual : Realizable pattern) :
    ∃ index : Fin 922, Nonempty (Embedding (kept index) pattern) := by
  obtain ⟨permutation, normalized⟩ :=
    Erdos132.ColourWordNormalization.exists_normalizing_permutation (wordOf pattern)
  let word : Fin 10 → Fin 6 := permutation ∘ wordOf pattern
  change Erdos132.FiniteWordPrefix.Normalized word at normalized
  let originalEmbedding := normalizationEmbedding pattern permutation
  have normalizedActual : Realizable (ofWord word) :=
    restrict_realization originalEmbedding actual
  have check := checked word normalized
  by_cases monochromatic : tag word = 2047
  · exact (Erdos132.FiveCatalogueGram.Pattern000.no_realization
      (restrict_realization (monochromaticEmbedding word check monochromatic)
        normalizedActual)).elim
  · let frame := regularEmbedding word check monochromatic
    let index := modelIndex word
    have targetActual : Realizable (model index) :=
      restrict_realization frame normalizedActual
    have retained : index.val < 922 := by
      by_contra outside
      let rejected : Fin 271 :=
        ⟨index.val - 922, by have bound := index.isLt; omega⟩
      have same : excluded rejected = model index := by
        unfold excluded
        congr 1
        apply Fin.ext
        dsimp [rejected]
        omega
      exact Erdos132.FiveCatalogueObstructions.excluded_not_realizable rejected
        (by simpa only [same] using targetActual)
    refine ⟨⟨index.val, retained⟩, ⟨?_⟩⟩
    change Embedding (model index) pattern
    exact originalEmbedding.comp frame

theorem contains_classified (ambient : Finset Plane) (pattern : Colouring 5 6)
    (actual : Contains ambient pattern) :
    ∃ index : Fin 922, Nonempty (Embedding (kept index) pattern) :=
  classified pattern (realizable actual)

theorem exists_kept_subset (ambient board : Finset Plane) (subset : board ⊆ ambient)
    (cardinality : board.card = 5)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 6) :
    ∃ index : Fin 922, Contains ambient (kept index) := by
  obtain ⟨pattern, actual⟩ := encode_subset subset cardinality (by decide : 0 < 6) few
  obtain ⟨index, ⟨embedding⟩⟩ := contains_classified ambient pattern actual
  exact ⟨index, restrict embedding actual⟩

end Erdos132.FiveFullCatalogue

#print axioms Erdos132.FiveFullCatalogue.classified
#print axioms Erdos132.FiveFullCatalogue.contains_classified
#print axioms Erdos132.FiveFullCatalogue.exists_kept_subset
