import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Erdos77Template

open Finset SimpleGraph

/-- Place the vertices in A slots. Red edges have disjoint slot sets whenever
the two parts of the red bipartition are placed against opposite endpoints. -/
theorem bipartite_area_budget {V : Type*} [Fintype V] (G : SimpleGraph V)
    (side : V → Bool) (cross : ∀ v w, G.Adj v w → side v ≠ side w)
    (a b : V → ℕ) (A B : ℕ)
    (vertex : ∀ v, a v ≤ A) (edge : ∀ v w, G.Adj v w → a v + a w ≤ A)
    (indep : ∀ C : Finset V, Gᶜ.IsClique (C : Set V) → (∑ v∈C,b v) ≤ B) :
    (∑ v,a v*b v) ≤ A*B := by
  classical
  let slots (v : V) := if side v = true then range (a v) else Ico (A-a v) A
  have inside (v : V) : slots v ⊆ range A := by
    intro j hj
    cases hs : side v with
    | false =>
      have hj' : j ∈ Ico (A-a v) A := by simpa [slots,hs] using hj
      exact mem_range.mpr (mem_Ico.mp hj').2
    | true =>
      have hj' : j ∈ range (a v) := by simpa [slots,hs] using hj
      exact mem_range.mpr ((mem_range.mp hj').trans_le (vertex v))
  have card (v : V) : (slots v).card = a v := by
    have hv := vertex v
    cases hs : side v <;> simp [slots,hs] <;> omega
  have slot_clique (j : ℕ) : Gᶜ.IsClique
      (((univ : Finset V).filter (fun v => j ∈ slots v)) : Set V) := by
    intro v hv w hw ne
    have jv : j∈slots v := (Finset.mem_filter.mp hv).2
    have jw : j∈slots w := (Finset.mem_filter.mp hw).2
    refine ⟨ne,?_⟩
    intro vw
    have sep := cross v w vw
    have room := edge v w vw
    cases sv : side v <;> cases sw : side w <;>
      simp [slots,sv,sw] at jv jw sep <;> omega
  have slice (v : V) :
      (range A).filter (fun j => j ∈ slots v) = slots v := by
    ext j
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨inside v h,h⟩⟩
  calc
    (∑ v,a v*b v) = ∑ v, ∑ j∈range A, if j∈slots v then b v else 0 := by
      apply sum_congr rfl
      intro v _
      rw [← sum_filter,slice]
      simp [card]
    _ = ∑ j∈range A, ∑ v, if j∈slots v then b v else 0 := sum_comm
    _ ≤ ∑ _j∈range A, B := by
      apply sum_le_sum
      intro j _
      rw [← sum_filter]
      exact indep _ (slot_clique j)
    _ = A*B := by simp

/-- Every red/blue colouring on four named points has a bipartite colour.
The six arguments correspond to pairs 01,02,03,12,13,23. This finite
table is discharged by the Lean kernel. -/
theorem four_point_bipartition (u v w x y z : Bool) :
    ∃ c p q r s : Bool,
      (u=c → p≠q) ∧ (v=c → p≠r) ∧ (w=c → p≠s) ∧
      (x=c → q≠r) ∧ (y=c → q≠s) ∧ (z=c → r≠s) := by
  cases u <;> cases v <;> cases w <;> cases x <;> cases y <;> cases z
  · exact ⟨true, false, false, false, false, by decide +kernel⟩
  · exact ⟨true, false, false, false, true, by decide +kernel⟩
  · exact ⟨true, false, false, false, true, by decide +kernel⟩
  · exact ⟨true, false, false, false, true, by decide +kernel⟩
  · exact ⟨true, false, false, true, false, by decide +kernel⟩
  · exact ⟨true, false, false, true, false, by decide +kernel⟩
  · exact ⟨true, false, false, true, true, by decide +kernel⟩
  · exact ⟨false, false, true, true, true, by decide +kernel⟩
  · exact ⟨true, false, false, false, true, by decide +kernel⟩
  · exact ⟨true, false, false, false, true, by decide +kernel⟩
  · exact ⟨true, false, false, false, true, by decide +kernel⟩
  · exact ⟨true, false, false, false, true, by decide +kernel⟩
  · exact ⟨false, false, true, true, false, by decide +kernel⟩
  · exact ⟨false, false, true, true, false, by decide +kernel⟩
  · exact ⟨false, false, true, true, false, by decide +kernel⟩
  · exact ⟨false, false, true, true, false, by decide +kernel⟩
  · exact ⟨true, false, false, true, false, by decide +kernel⟩
  · exact ⟨true, false, false, true, false, by decide +kernel⟩
  · exact ⟨false, false, true, false, true, by decide +kernel⟩
  · exact ⟨false, false, true, false, true, by decide +kernel⟩
  · exact ⟨true, false, false, true, false, by decide +kernel⟩
  · exact ⟨true, false, false, true, false, by decide +kernel⟩
  · exact ⟨false, false, true, false, true, by decide +kernel⟩
  · exact ⟨false, false, true, false, true, by decide +kernel⟩
  · exact ⟨true, false, false, true, true, by decide +kernel⟩
  · exact ⟨false, false, true, false, false, by decide +kernel⟩
  · exact ⟨false, false, true, false, true, by decide +kernel⟩
  · exact ⟨false, false, true, false, false, by decide +kernel⟩
  · exact ⟨false, false, true, true, false, by decide +kernel⟩
  · exact ⟨false, false, true, false, false, by decide +kernel⟩
  · exact ⟨false, false, true, false, true, by decide +kernel⟩
  · exact ⟨false, false, true, false, false, by decide +kernel⟩
  · exact ⟨true, false, true, false, false, by decide +kernel⟩
  · exact ⟨false, false, false, true, true, by decide +kernel⟩
  · exact ⟨true, false, true, false, false, by decide +kernel⟩
  · exact ⟨false, false, false, true, true, by decide +kernel⟩
  · exact ⟨true, false, true, false, false, by decide +kernel⟩
  · exact ⟨false, false, false, true, true, by decide +kernel⟩
  · exact ⟨true, false, true, false, false, by decide +kernel⟩
  · exact ⟨false, false, false, true, true, by decide +kernel⟩
  · exact ⟨true, false, true, false, true, by decide +kernel⟩
  · exact ⟨false, false, false, true, true, by decide +kernel⟩
  · exact ⟨false, false, false, true, false, by decide +kernel⟩
  · exact ⟨false, false, false, true, false, by decide +kernel⟩
  · exact ⟨false, false, true, true, false, by decide +kernel⟩
  · exact ⟨false, false, false, true, true, by decide +kernel⟩
  · exact ⟨false, false, false, true, false, by decide +kernel⟩
  · exact ⟨false, false, false, true, false, by decide +kernel⟩
  · exact ⟨true, false, true, true, false, by decide +kernel⟩
  · exact ⟨false, false, false, true, true, by decide +kernel⟩
  · exact ⟨false, false, true, false, true, by decide +kernel⟩
  · exact ⟨false, false, false, true, true, by decide +kernel⟩
  · exact ⟨false, false, false, false, true, by decide +kernel⟩
  · exact ⟨false, false, false, false, true, by decide +kernel⟩
  · exact ⟨false, false, false, false, true, by decide +kernel⟩
  · exact ⟨false, false, false, false, true, by decide +kernel⟩
  · exact ⟨true, false, true, true, true, by decide +kernel⟩
  · exact ⟨false, false, false, true, true, by decide +kernel⟩
  · exact ⟨false, false, false, true, false, by decide +kernel⟩
  · exact ⟨false, false, false, true, false, by decide +kernel⟩
  · exact ⟨false, false, false, false, true, by decide +kernel⟩
  · exact ⟨false, false, false, false, true, by decide +kernel⟩
  · exact ⟨false, false, false, false, true, by decide +kernel⟩
  · exact ⟨false, false, false, false, false, by decide +kernel⟩

/-- Expose the four-point truth table on the actual adjacency predicate. -/
theorem four_point_graph (G : SimpleGraph (Fin 4)) :
    (∃ side : Fin 4 → Bool, ∀ i j, G.Adj i j → side i ≠ side j) ∨
    (∃ side : Fin 4 → Bool, ∀ i j, Gᶜ.Adj i j → side i ≠ side j) := by
  classical
  obtain ⟨c,p,q,r,s,h01,h02,h03,h12,h13,h23⟩ := four_point_bipartition
    (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
  let side : Fin 4 → Bool := ![p,q,r,s]
  have sep (i j : Fin 4) : i≠j → decide (G.Adj i j)=c → side i≠side j := by
    fin_cases i <;> fin_cases j <;> simp_all [side,G.adj_comm,ne_comm]
    all_goals
      intro hedge
      apply h01
      simpa only [show G.Adj (1 : Fin 4) 0 = G.Adj 0 1 from propext (G.adj_comm 1 0)] using hedge
  cases hc : c with
  | false =>
    right
    refine ⟨side,fun i j h => sep i j h.1 ?_⟩
    rw [hc]
    exact decide_eq_false h.2
  | true =>
    left
    refine ⟨side,fun i j h => sep i j h.ne ?_⟩
    rw [hc]
    exact decide_eq_true h

/-- The actual weighted cap over all monochromatic cliques. -/
def WeightCap {V : Type*} (G : SimpleGraph V) (a : V → ℕ) (A : ℕ) : Prop :=
  ∀ C : Finset V, G.IsClique (C : Set V) → (∑ i∈C,a i) ≤ A

private theorem bipartite_weight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (side : V → Bool) (cross : ∀ i j, G.Adj i j → side i ≠ side j)
    (a b : V → ℕ) (A B : ℕ) (red : WeightCap G a A) (blue : WeightCap Gᶜ b B) :
    (∑ i,a i*b i) ≤ A*B := by
  classical
  apply bipartite_area_budget G side cross a b A B _ _ blue
  · intro i
    have hc : G.IsClique (({i} : Finset V) : Set V) := by
      simpa only [Finset.coe_singleton] using (SimpleGraph.isClique_singleton (G:=G) i)
    simpa using red {i} hc
  · intro i j hij
    have hc : G.IsClique (({i,j} : Finset V) : Set V) := by
      simpa only [Finset.coe_insert,Finset.coe_singleton] using
        (SimpleGraph.isClique_pair.mpr (fun _ => hij))
    simpa [hij.ne] using red {i,j} hc

/-- Any four vertices obey a linear area budget. Both hypotheses quantify
over the literal clique families of the input graph and its complement. -/
theorem four_vertex_area (G : SimpleGraph (Fin 4)) (a b : Fin 4 → ℕ)
    (A B : ℕ) (red : WeightCap G a A) (blue : WeightCap Gᶜ b B) :
    (∑ i,a i*b i) ≤ A*B := by
  obtain ⟨side,cross⟩ | ⟨side,cross⟩ := four_point_graph G
  · exact bipartite_weight G side cross a b A B red blue
  · have reverseCap : WeightCap Gᶜᶜ a A := by simpa only [compl_compl] using red
    have inequality := bipartite_weight Gᶜ side cross b a B A blue reverseCap
    simpa only [Nat.mul_comm] using inequality

end Erdos77Template

#print axioms Erdos77Template.bipartite_area_budget
#print axioms Erdos77Template.four_point_bipartition
#print axioms Erdos77Template.four_point_graph
#print axioms Erdos77Template.four_vertex_area
