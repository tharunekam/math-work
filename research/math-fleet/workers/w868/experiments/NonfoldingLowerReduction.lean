import W868Draft.EndpointQuotient
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace W868.SmallestNonfold

open SimpleGraph Erdos595Research.EndpointQuotient

/-- This isolates the exact finite graph statement needed from the critical
graph census. Labels need not inject into their realizing host. -/
theorem fold_of_small_graph_colourability {X : Type*} [Fintype X] (T : X → X → X → Prop)
    (given : Realizable T) (k : ℕ) (bound : Fintype.card X ≤ k)
    (finite_graphs : ∀ n (H : SimpleGraph (Fin n)), H.CliqueFree 4 →
      Nat.card H.edgeSet ≤ k → H.Colorable 4) :
    ∃ f : X → Fin 3, ∀ a b c, T a b c → f a ≠ f b ∧ f b ≠ f c ∧ f c ≠ f a := by
  classical
  obtain ⟨n,G,free,e,realizes⟩ := given
  let labels (x : X) : Sym2 (Fin n) := (e x).val
  let H := SimpleGraph.fromEdgeSet (Set.range labels)
  have members (q : Sym2 (Fin n)) :
      q ∈ H.edgeSet ↔ q ∈ Set.range labels ∧ ¬q.IsDiag := by
    rw [show H.edgeSet = Set.range labels \ Sym2.diagSet from edgeSet_fromEdgeSet _]
    rfl
  let edge (x : X) : H.edgeSet := ⟨labels x, (members _).mpr
    ⟨⟨x,rfl⟩,G.not_isDiag_of_mem_edgeSet (e x).property⟩⟩
  have onto : Function.Surjective edge := by
    intro q
    obtain ⟨x,hx⟩ := ((members q.val).mp q.property).1
    exact ⟨x,Subtype.ext hx⟩
  have le : H ≤ G := by
    apply edgeSet_subset_edgeSet.mp
    intro q hq
    obtain ⟨x,rfl⟩ := ((members q).mp hq).1
    exact (e x).property
  have small : Nat.card H.edgeSet ≤ k := by
    have h := Nat.card_le_card_of_surjective edge onto
    exact h.trans (by simpa only [Nat.card_eq_fintype_card] using bound)
  have subfree : H.CliqueFree 4 := by
    intro s hs
    apply free s
    refine ⟨?_, hs.2⟩
    intro a ha b hb ne
    exact le (hs.1 ha hb ne)
  obtain ⟨colour⟩ := finite_graphs n H subfree small
  exact W868.four_colours_fold T H edge colour (fun _ _ h => colour.valid h) realizes

end W868.SmallestNonfold

#print axioms W868.SmallestNonfold.fold_of_small_graph_colourability
