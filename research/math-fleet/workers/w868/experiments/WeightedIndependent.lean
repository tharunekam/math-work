import W868Draft.EightEdgeColour
import W868Draft.IndependentDeletion

namespace W868.IndependentDeletion

open SimpleGraph

/-- An independent set in any non-four-colourable 28-edge K₄-free graph
meets at most nineteen edges, even when the degrees on that set differ. -/
theorem independent_incidence_le_nineteen {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (free : G.CliqueFree 4) (cap : Nat.card G.edgeSet ≤ 28)
    (hard : ¬G.Colorable 4) (stable : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) :
    S.sum (fun x => Nat.card (G.neighborSet x)) ≤ 19 := by
  classical
  by_contra exceeds
  let H := G.induce (S : Set V)ᶜ
  have budget := edge_budget G S stable
  have total : G.edgeFinset.card ≤ 28 := by
    simpa only [Nat.card_eq_fintype_card,G.card_edgeSet] using cap
  have heavy : 20 ≤ S.sum (fun x => G.degree x) := by
    simpa only [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] using
      (show 20 ≤ S.sum (fun x => Nat.card (G.neighborSet x)) by omega)
  have small : H.edgeFinset.card ≤ 8 := by
    change S.sum (fun x => G.degree x) + H.edgeFinset.card ≤ G.edgeFinset.card at budget
    omega
  have small' : Nat.card H.edgeSet ≤ 8 := by
    simpa only [Nat.card_eq_fintype_card,H.card_edgeSet] using small
  exact hard (colorable_succ G (S : Set V) stable
    (W868.EightEdge.three_colour_of_eight_edges H
      ((G.cliqueFree_induce_iff _ _).mpr free.cliqueFreeOn) small'))

theorem weighted_independent {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (free : G.CliqueFree 4) (cap : Nat.card G.edgeSet ≤ 28) (hard : ¬G.Colorable 4)
    (stable : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) (d : Nat)
    (low : ∀ x ∈ S, d ≤ Nat.card (G.neighborSet x)) : d*S.card ≤ 19 := by
  classical
  calc
    d*S.card = S.sum (fun _ => d) := by simp [Nat.mul_comm]
    _ ≤ S.sum (fun x => Nat.card (G.neighborSet x)) := Finset.sum_le_sum low
    _ ≤ 19 := independent_incidence_le_nineteen G S free cap hard stable

end W868.IndependentDeletion

#print axioms W868.IndependentDeletion.independent_incidence_le_nineteen
#print axioms W868.IndependentDeletion.weighted_independent
