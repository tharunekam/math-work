import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import W868Draft.CriticalRemainder

set_option autoImplicit false
set_option warningAsError true

namespace W868.NineEdgeColour

open SimpleGraph
open scoped BigOperators

/-- No clique hypothesis is needed: ten edges are required even to obstruct
an ordinary proper four-colouring of a finite simple graph. -/
theorem four_colour_of_nine_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (edges : Nat.card G.edgeSet ≤ 9) : G.Colorable 4 := by
  classical
  by_contra bad
  obtain ⟨s, hard, deletions⟩ := W868.CriticalRemainder.exists_critical_remainder G bad
  let H := G.induce (s : Set V)
  let copy : H ↪g G := SimpleGraph.Embedding.induce (s : Set V)
  have cap : Nat.card H.edgeSet ≤ 9 :=
    (Nat.card_le_card_of_injective _ copy.mapEdgeSet.injective).trans edges
  have edgeCap : H.edgeFinset.card ≤ 9 := by
    simpa only [Nat.card_eq_fintype_card, H.card_edgeSet] using cap
  have minDeg (v : (s : Set V)) : 4 ≤ H.degree v := by
    obtain ⟨_, _, _, d⟩ := deletions v
    change 4 ≤ Nat.card (H.neighborSet v) at d
    rw [Nat.card_eq_fintype_card, H.card_neighborSet_eq_degree] at d
    exact d
  have sum : (∑ _ : (s : Set V), (4 : ℕ)) ≤ ∑ v : (s : Set V), H.degree v :=
    Finset.sum_le_sum (fun v _ => minDeg v)
  rw [H.sum_degrees_eq_twice_card_edges] at sum
  have bound : Fintype.card ↥(s : Set V) * 4 ≤ 2 * H.edgeFinset.card := by simpa using sum
  have short : Fintype.card ↥(s : Set V) ≤ 4 := by omega
  let idx : ↥(s : Set V) ↪ Fin 4 := (Fintype.equivFin ↥(s : Set V)).toEmbedding.trans (Fin.castLEEmb short)
  exact hard ⟨SimpleGraph.Coloring.mk idx (fun {x y} xy h => xy.ne (idx.injective h))⟩

/-- Three colours for unordered edges between four vertex colours, by
nonzero difference in the Klein four-group. Diagonal entries are unused. -/
def difference : Fin 4 → Fin 4 → Fin 3 :=
  let r : Vector (Vector (Fin 3) 4) 4 := ⟨#[
    ⟨#[0,0,1,2],rfl⟩, ⟨#[0,0,2,1],rfl⟩,
    ⟨#[1,2,0,0],rfl⟩, ⟨#[2,1,0,0],rfl⟩],rfl⟩
  fun x y => (r.get x).get y

theorem difference_symm : ∀ x y, difference x y = difference y x := by decide

theorem difference_triangle : ∀ x y z, x ≠ y → y ≠ z → z ≠ x →
    difference x y ≠ difference y z ∧ difference y z ≠ difference z x ∧
      difference z x ≠ difference x y := by decide

/-- Every actual triangle, hence every prescribed subfamily, maps to the
three distinct edges of one K₃. The map is symmetric on its endpoints. -/
theorem folds_all_triangles {V : Type*} [Fintype V] (G : SimpleGraph V)
    (edges : Nat.card G.edgeSet ≤ 9) :
    ∃ edge : V → V → Fin 3, (∀ x y, edge x y = edge y x) ∧
      ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
        edge x y ≠ edge y z ∧ edge y z ≠ edge z x ∧ edge z x ≠ edge x y := by
  obtain ⟨c⟩ := four_colour_of_nine_edges G edges
  exact ⟨fun x y => difference (c x) (c y), fun _ _ => difference_symm _ _,
    fun _ _ _ xy yz zx => difference_triangle _ _ _ (c.valid xy) (c.valid yz) (c.valid zx)⟩

end W868.NineEdgeColour

#print axioms W868.NineEdgeColour.four_colour_of_nine_edges
#print axioms W868.NineEdgeColour.difference_symm
#print axioms W868.NineEdgeColour.difference_triangle
#print axioms W868.NineEdgeColour.folds_all_triangles
