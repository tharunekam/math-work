import EndpointCycles

/-! Two old vertices joined by a simple path with 2, 6 or 14 edges cannot share a new
neighbor in a graph with no cycle of power-of-two length at least four. -/

namespace W402.FreshNeighbors
open SimpleGraph

theorem cycle_through_extra {V : Type*} (G : SimpleGraph V) (first extra : V)
    (tail : List V) (large : 3 ≤ tail.length + 2)
    (distinct : (first :: tail).Nodup) (outside : extra ∉ first :: tail)
    (chain : (first :: tail).IsChain G.Adj) (enter : G.Adj extra first)
    (leave : G.Adj ((first :: tail).getLast (by simp)) extra) :
    cycleGraph (tail.length + 2) ⊑ G := by
  apply W402.cycle_of_ring G (extra :: first :: tail)
  · exact large
  · exact List.nodup_cons.mpr ⟨outside, distinct⟩
  · exact List.isChain_cons_cons.mpr ⟨enter, chain⟩
  · intro _
    exact leave

theorem no_shared_fresh_neighbor {V : Type*} (G : SimpleGraph V)
    (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2 ^ e) ⊑ G)
    (first extra : V) (tail : List V) (lengths : tail.length = 2 ∨ tail.length = 6 ∨ tail.length = 14)
    (distinct : (first :: tail).Nodup) (outside : extra ∉ first :: tail)
    (chain : (first :: tail).IsChain G.Adj) (left : G.Adj first extra) :
    ¬ G.Adj ((first :: tail).getLast (by simp)) extra := by
  intro right
  have large : 3 ≤ tail.length + 2 := by omega
  have cycle := cycle_through_extra G first extra tail large distinct outside chain left.symm right
  rcases lengths with h | h | h
  · exact free 2 (by decide) (by simpa only [h] using cycle)
  · exact free 3 (by decide) (by simpa only [h] using cycle)
  · exact free 4 (by decide) (by simpa only [h] using cycle)

end W402.FreshNeighbors

#print axioms W402.FreshNeighbors.cycle_through_extra
#print axioms W402.FreshNeighbors.no_shared_fresh_neighbor
