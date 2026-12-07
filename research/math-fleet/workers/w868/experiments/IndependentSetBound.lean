import W868Draft.EightEdgeColour
import W868Draft.IndependentDeletion

namespace W868.IndependentDeletion

open SimpleGraph

/-- An independent set in a K₄-free graph with at most 28 edges and minimum
degree at least four has size at most four whenever the graph is not four-colourable. -/
theorem at_most_four {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (free : G.CliqueFree 4) (edgeCap : Nat.card G.edgeSet ≤ 28)
    (low : ∀ v, 4 ≤ Nat.card (G.neighborSet v)) (hard : ¬ G.Colorable 4)
    (indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) : S.card ≤ 4 := by
  classical
  by_contra wrong
  have minimum (x : V) (_ : x ∈ S) : 4 ≤ G.degree x := by
    simpa only [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] using low x
  have allEdges : G.edgeFinset.card ≤ 28 := by
    simpa only [Nat.card_eq_fintype_card,G.card_edgeSet] using edgeCap
  apply hard
  apply colorable_four_of_five G S indep (by omega) minimum allEdges
  intro remaining
  let H := G.induce (S : Set V)ᶜ
  have cap : Nat.card H.edgeSet ≤ 8 := by
    simpa only [Nat.card_eq_fintype_card,H.card_edgeSet] using remaining
  exact W868.EightEdge.three_colour_of_eight_edges H ((G.cliqueFree_induce_iff _ _).mpr free.cliqueFreeOn) cap

end W868.IndependentDeletion

#print axioms W868.IndependentDeletion.at_most_four
