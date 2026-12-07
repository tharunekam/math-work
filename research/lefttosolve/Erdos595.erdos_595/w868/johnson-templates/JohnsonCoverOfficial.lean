import W868Draft.JohnsonCoverGluing
import W868Draft.FullChromaticLayers

set_option autoImplicit false
set_option warningAsError true

namespace W868.JohnsonGeometry
open SimpleGraph
universe u v

theorem covered_iff_official {V : Type u} (G : SimpleGraph V) :
    CountablyCovered G ↔ Erdos595.IsCountableUnionOfTriangleFree G :=
  W868.FullChromaticLayers.official_cover G

/-- Erdős 595's exact covering predicate for arbitrary-rank supports with one
deletion and one insertion per edge. The two local obligations are necessary
and sufficient, and there is no finiteness or induced-family hypothesis. -/
theorem official_single_swap_iff {V : Type u} {α : Type v} (G : SimpleGraph V)
    (s : V → Set α) (moves : ∀ ⦃x y⦄, G.Adj x y → Swap (s x) (s y)) :
    Erdos595.IsCountableUnionOfTriangleFree G ↔
      (∀ T, Erdos595.IsCountableUnionOfTriangleFree (slice G (fun x y => s x ∪ s y)
        (fun x y => Set.union_comm (s x) (s y)) T)) ∧
      (∀ R, Erdos595.IsCountableUnionOfTriangleFree (slice G (fun x y => s x ∩ s y)
        (fun x y => Set.inter_comm (s x) (s y)) R)) := by
  simpa only [covered_iff_official] using single_swap_cover_iff G s moves

end W868.JohnsonGeometry

#print axioms W868.JohnsonGeometry.covered_iff_official
#print axioms W868.JohnsonGeometry.official_single_swap_iff
