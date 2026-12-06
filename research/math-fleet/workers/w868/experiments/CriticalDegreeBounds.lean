import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.SetTheory.Cardinal.Finite

namespace W868.CriticalBlocks

open SimpleGraph
open scoped BigOperators

/-- Degree-sum bounds for a vertex-critical four-colouring obstruction on at
most 28 edges. Equality in the vertex bound forces every degree to be four. -/
theorem degree_bounds {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (four : ∀ x, 4 ≤ Nat.card (G.neighborSet x))
    (edgeBound : Nat.card G.edgeSet ≤ 28) :
    ∃ v : V, (∀ x, Nat.card (G.neighborSet v) ≤ Nat.card (G.neighborSet x)) ∧
      4 ≤ Nat.card (G.neighborSet v) ∧
      Nat.card (G.neighborSet v) * Fintype.card V ≤ 56 ∧
      Fintype.card V ≤ 14 ∧
      (Fintype.card V = 14 → ∀ x, Nat.card (G.neighborSet x) = 4) := by
  classical
  have degree (x : V) : Nat.card (G.neighborSet x) = G.degree x := by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  have lower (x : V) : 4 ≤ G.degree x := (four x).trans_eq (degree x)
  have edges : G.edgeFinset.card ≤ 28 := by
    simpa only [Nat.card_eq_fintype_card, G.card_edgeSet] using edgeBound
  have sumBound : (∑ x, G.degree x) ≤ 56 := by
    rw [G.sum_degrees_eq_twice_card_edges]
    omega
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have least (x : V) : G.degree v ≤ G.degree x := hv ▸ G.minDegree_le_degree x
  have bound : Fintype.card V * G.degree v ≤ 56 := by
    calc
      Fintype.card V * G.degree v = ∑ _ : V, G.degree v := by simp
      _ ≤ ∑ x, G.degree x := Finset.sum_le_sum (fun x _ => least x)
      _ ≤ 56 := sumBound
  have fourBound : Fintype.card V * 4 ≤ 56 :=
    (Nat.mul_le_mul_left _ (lower v)).trans bound
  refine ⟨v, fun x => by simpa only [degree] using least x, four v,
    by simpa only [degree, Nat.mul_comm] using bound, by omega, ?_⟩
  intro n14 x
  rw [degree]
  by_contra neq
  have bigger : 4 < G.degree x := lt_of_le_of_ne (lower x) (fun eq => neq eq.symm)
  have strict : (∑ _ : V, (4 : ℕ)) < ∑ y, G.degree y :=
    Finset.sum_lt_sum (fun y _ => lower y) ⟨x, Finset.mem_univ _, bigger⟩
  have exactSum : (∑ _ : V, (4 : ℕ)) = 56 := by simp [n14]
  omega

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.degree_bounds
