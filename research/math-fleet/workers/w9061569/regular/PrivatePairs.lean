import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic

namespace Erdos552

/-- For a cross block with rows (a,b) and (c,d), opposite degree parities
make each entry the complement of the xor on its opposite diagonal.
The resulting all-ones block supplies a four-cycle. -/
theorem private_pair_block_opposite_parity :
    ∀ a b c d : Bool,
      Bool.xor b c = !a → Bool.xor a d = !b →
      Bool.xor a d = !c → Bool.xor b c = !d →
      a = true ∧ b = true ∧ c = true ∧ d = true := by
  decide

/-- Equal degree parities make the entries on each diagonal agree. In a
four-cycle-free graph, the only possible blocks are zero and the two
permutation matrices. -/
theorem private_pair_block_same_parity :
    ∀ a b c d : Bool,
      Bool.xor b c = false → Bool.xor a d = false →
      ¬ (a = true ∧ b = true ∧ c = true ∧ d = true) →
      (a = false ∧ b = false ∧ c = false ∧ d = false) ∨
      (a = true ∧ b = false ∧ c = false ∧ d = true) ∨
      (a = false ∧ b = true ∧ c = true ∧ d = false) := by
  decide

/-- Vertices covered by both endpoints of a leave edge inject into the
product of the two endpoint neighborhoods. The first hypothesis expresses
the at-most-one common-neighbor property of a four-cycle-free graph. -/
theorem common_neighbor_grid_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (sites : Finset V)
    (hunique : ∀ i j : V, i ≠ j → ∀ w z : V,
      G.Adj i w → G.Adj j w → G.Adj i z → G.Adj j z → w = z)
    (hdisjoint : ∀ i, G.Adj u i → G.Adj v i → False)
    (hcovered : ∀ w ∈ sites, (∃ i, G.Adj u i ∧ G.Adj i w) ∧
      (∃ j, G.Adj v j ∧ G.Adj j w)) :
    sites.card ≤ G.degree u * G.degree v := by
  classical
  have left (w : ↥sites) : ∃ i, G.Adj u i ∧ G.Adj i w := (hcovered w w.property).1
  have right (w : ↥sites) : ∃ j, G.Adj v j ∧ G.Adj j w := (hcovered w w.property).2
  choose x hx using left
  choose y hy using right
  let f (w : ↥sites) : ↥(G.neighborFinset u) × ↥(G.neighborFinset v) :=
    (⟨x w, (G.mem_neighborFinset u (x w)).2 (hx w).1⟩,
     ⟨y w, (G.mem_neighborFinset v (y w)).2 (hy w).1⟩)
  have hinj : Function.Injective f := by
    intro w z e
    have he : x w = x z := congrArg
      (fun t : ↥(G.neighborFinset u) × ↥(G.neighborFinset v) => t.1.val) e
    have hf : y w = y z := congrArg
      (fun t : ↥(G.neighborFinset u) × ↥(G.neighborFinset v) => t.2.val) e
    have hxy : x w ≠ y w := by
      intro e'
      apply hdisjoint (x w) (hx w).1
      simpa only [e'] using (hy w).1
    apply Subtype.ext
    exact hunique _ _ hxy _ _ (hx w).2 (hy w).2
      (by simpa only [he] using (hx z).2) (by simpa only [hf] using (hy z).2)
  simpa only [Fintype.card_coe, Fintype.card_prod, SimpleGraph.card_neighborFinset_eq_degree]
    using Fintype.card_le_of_injective f hinj

/-- If each vertex except the two private endpoints is covered by both,
their degree product bounds the number of other vertices. -/
theorem private_pair_order_le_degree_product_add_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (huv : u ≠ v)
    (hunique : ∀ i j : V, i ≠ j → ∀ w z : V,
      G.Adj i w → G.Adj j w → G.Adj i z → G.Adj j z → w = z)
    (hdisjoint : ∀ i, G.Adj u i → G.Adj v i → False)
    (hcovered : ∀ w : V, w ≠ u → w ≠ v →
      (∃ i, G.Adj u i ∧ G.Adj i w) ∧ (∃ j, G.Adj v j ∧ G.Adj j w)) :
    Fintype.card V ≤ G.degree u * G.degree v + 2 := by
  classical
  have bound := common_neighbor_grid_bound G u v ({u, v} : Finset V)ᶜ hunique hdisjoint
    (by
      intro w hw
      have hn : w ≠ u ∧ w ≠ v := by simpa using hw
      exact hcovered w hn.1 hn.2)
  have hcard := Finset.card_add_card_compl ({u, v} : Finset V)
  have htwo : ({u, v} : Finset V).card = 2 := by simp [huv]
  omega

end Erdos552

#print axioms Erdos552.private_pair_block_opposite_parity
#print axioms Erdos552.private_pair_block_same_parity
#print axioms Erdos552.common_neighbor_grid_bound
#print axioms Erdos552.private_pair_order_le_degree_product_add_two
