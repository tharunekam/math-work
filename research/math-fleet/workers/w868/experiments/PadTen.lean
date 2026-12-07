import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite

namespace W868.CriticalBlocks

open SimpleGraph

/-- Pad an obstruction of order at most ten with isolated vertices. The result
retains exactly the original edge count, four-clique exclusion and failure
of four-colourability, which are the inputs to the unrestricted order-ten case. -/
theorem pad_to_ten {V : Type*} [Fintype V] (G : SimpleGraph V)
    (small : Fintype.card V ≤ 10) (free : G.CliqueFree 4) (hard : ¬ G.Colorable 4) :
    ∃ (H : SimpleGraph (Fin 10)) (copy : G ↪g H),
      H.CliqueFree 4 ∧ Nat.card H.edgeSet = Nat.card G.edgeSet ∧ ¬ H.Colorable 4 ∧
      ∀ x, x ∉ Set.range copy → ∀ y, ¬ H.Adj x y := by
  classical
  let idx : V ↪ Fin 10 := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb small)
  let copy : G ↪g G.map idx := SimpleGraph.Embedding.map idx G
  refine ⟨G.map idx,copy,?_,?_,fun h => hard (Colorable.of_hom copy.toRelHom h),?_⟩
  · intro t clique
    obtain ⟨s,hs,_⟩ := (SimpleGraph.isNClique_map_iff (by decide : 1 < 4)).mp clique
    exact free s hs
  · simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] using
      SimpleGraph.card_edgeFinset_map idx G
  · intro x outside y adj
    obtain ⟨u,_,_,e,_⟩ := (SimpleGraph.map_adj idx G x y).mp adj
    exact outside ⟨u,e⟩

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.pad_to_ten
