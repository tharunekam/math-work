import Ray
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace OrdinalRay

open SimpleGraph

/-- Extending a graph along an injection by adding isolated vertices
preserves and reflects the existence of an infinite simple path. -/
theorem hasRay_map_embedding_iff {V W : Type*} (G : SimpleGraph V) (e : V ↪ W) :
    HasRay (G.map e) ↔ HasRay G := by
  constructor
  · rintro ⟨f, inj, adj⟩
    have present (n : ℕ) : ∃ x, e x = f n := by
      obtain ⟨x, _, _, eq, _⟩ := (SimpleGraph.map_adj e G _ _).mp (adj n)
      exact ⟨x, eq⟩
    choose g hg using present
    refine ⟨g, fun {i j} eq => inj ((hg i).symm.trans ((congrArg e eq).trans (hg j))), ?_⟩
    intro n
    apply (SimpleGraph.map_adj_apply (G := G) (f := e)).mp
    simpa only [hg] using adj n
  · rintro ⟨f, inj, adj⟩
    exact ⟨e ∘ f, e.injective.comp inj, fun n => SimpleGraph.map_adj_apply.mpr (adj n)⟩

end OrdinalRay

#print axioms OrdinalRay.hasRay_map_embedding_iff
