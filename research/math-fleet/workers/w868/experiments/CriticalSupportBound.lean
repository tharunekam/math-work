import W868Draft.CriticalDegreeBounds
import W868Draft.CriticalRemainder
import W868Draft.FourteenColourExtension

namespace W868.CriticalBlocks

open SimpleGraph

/-- A failure of four-colourability on at most 28 edges has an induced
critical support on at most thirteen vertices. The chosen vertex has minimum
degree, and all four colours occur among its neighbours in every proper
colouring of the corresponding deletion. -/
theorem exists_critical_support_le_thirteen {V : Type*} [Fintype V] (G : SimpleGraph V)
    (free : G.CliqueFree 4) (edges : Nat.card G.edgeSet ≤ 28) (bad : ¬ G.Colorable 4) :
    ∃ s : Finset V, let H := G.induce (s : Set V)
      H.CliqueFree 4 ∧ Nat.card H.edgeSet ≤ 28 ∧ Fintype.card s ≤ 13 ∧ ¬ H.Colorable 4 ∧
      (∀ w : s, ∃ c : s → Fin 4,
        (∀ x y, x ≠ w → y ≠ w → H.Adj x y → c x ≠ c y) ∧
        (∀ a : Fin 4, ∃ y, H.Adj w y ∧ c y = a) ∧ 4 ≤ Nat.card (H.neighborSet w)) ∧
      ∃ v : s, (∀ x, Nat.card (H.neighborSet v) ≤ Nat.card (H.neighborSet x)) ∧
        Nat.card (H.neighborSet v) * Fintype.card s ≤ 56 := by
  classical
  obtain ⟨s,hard,deletions⟩ := CriticalRemainder.exists_critical_remainder G bad
  let H := G.induce (s : Set V)
  have embed : H ↪g G := SimpleGraph.Embedding.induce (s : Set V)
  have subfree : H.CliqueFree 4 := (G.cliqueFree_induce_iff _ _).mpr free.cliqueFreeOn
  have small : Nat.card H.edgeSet ≤ 28 :=
    (Nat.card_le_card_of_injective _ embed.mapEdgeSet.injective).trans edges
  let _ : Nonempty s := by
    by_contra empty
    let _ : IsEmpty s := not_nonempty_iff.mp empty
    exact hard (SimpleGraph.Colorable.of_isEmpty 4)
  have four (x : s) : 4 ≤ Nat.card (H.neighborSet x) := by
    obtain ⟨_,_,_,deg⟩ := deletions x
    exact deg
  obtain ⟨v,least,_,product,nBound,regular⟩ := degree_bounds H four small
  have ne : Fintype.card s ≠ 14 := by
    intro eq
    apply hard
    apply four_colour_at_fourteen H eq (regular eq) subfree
    intro x
    obtain ⟨c,off,_,_⟩ := deletions x
    exact ⟨c,off⟩
  have supportSize : Fintype.card s ≤ 14 := nBound
  exact ⟨s,subfree,small,by omega,hard,deletions,v,least,product⟩

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.exists_critical_support_le_thirteen
