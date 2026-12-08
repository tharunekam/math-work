module
prelude
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Independent vertex deletion and the finite edge budget -/

public section

namespace W868.IndependentDeletion

open SimpleGraph Finset

/-- Edges on the complement and the incidence stars of independent vertices
form pairwise disjoint subsets of the original edge set. -/
theorem edge_budget {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (indep : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) :
    S.sum (fun v => G.degree v) + (G.induce (S : Set V)ᶜ).edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  let T : Set V := (S : Set V)ᶜ
  let A := S.biUnion (fun v => G.incidenceFinset v)
  let B := G.edgeFinset ∩ T.toFinset.sym2
  have stars : (S : Set V).PairwiseDisjoint (fun v => G.incidenceFinset v) := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact indep x hx y hy (G.adj_of_mem_incidenceSet ne (by simpa using he) (by simpa using hf))
  have aCard : A.card = S.sum (fun v => G.degree v) := by
    simpa [A] using Finset.card_biUnion stars
  have bCard : B.card = (G.induce T).edgeFinset.card := by
    change (G.edgeFinset ∩ T.toFinset.sym2).card = _
    rw [← SimpleGraph.map_edgeFinset_induce (G := G) (s := T), Finset.card_map]
  have apart : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e he hb
    obtain ⟨v, hv, hve⟩ := Finset.mem_biUnion.mp he
    have hve' : e ∈ G.incidenceSet v := by simpa using hve
    have outside := Finset.mem_sym2_iff.mp (Finset.mem_inter.mp hb).2 v hve'.2
    exact (show v ∉ S by simpa [T] using outside) hv
  have sub : A ∪ B ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with ha | hb
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ha
      exact G.incidenceFinset_subset v hv
    · exact (Finset.mem_inter.mp hb).1
  calc
    S.sum (fun v => G.degree v) + (G.induce (S : Set V)ᶜ).edgeFinset.card =
      A.card + B.card := by rw [aCard, bCard]
    _ = (A ∪ B).card := (Finset.card_union_of_disjoint apart).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card sub

/-- One fresh color suffices to restore an independent vertex set. -/
theorem colorable_succ {V : Type*} (G : SimpleGraph V) (S : Set V) {n : ℕ}
    (indep : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) (colored : (G.induce Sᶜ).Colorable n) :
    G.Colorable (n + 1) := by
  classical
  obtain ⟨c⟩ := colored
  let f : V → Fin (n + 1) := fun x =>
    if hx : x ∈ S then Fin.last n else (c ⟨x, hx⟩).castSucc
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · exact (indep _ hx _ hy hxy).elim
  · simpa [f,hx,hy] using (Fin.castSucc_ne_last (c ⟨y,hy⟩)).symm
  · simp [f, hx, hy]
  · have h := c.valid (show (G.induce Sᶜ).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
    simpa [f, hx, hy] using h

/-- Reduction of the independent-set cut to three-colorability of the
induced complement with its checked eight-edge budget. -/
theorem colorable_four_of_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (indep : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) (five : 5 ≤ S.card)
    (minimum : ∀ x ∈ S, 4 ≤ G.degree x) (budget : G.edgeFinset.card ≤ 28)
    (small : (G.induce (S : Set V)ᶜ).edgeFinset.card ≤ 8 →
      (G.induce (S : Set V)ᶜ).Colorable 3) : G.Colorable 4 := by
  have lb : 4 * S.card ≤ S.sum (fun v => G.degree v) := by
    calc
      4 * S.card = S.sum (fun _ => 4) := by simp [Nat.mul_comm]
      _ ≤ S.sum (fun v => G.degree v) := Finset.sum_le_sum minimum
  have edges := edge_budget G S indep
  have rest : (G.induce (S : Set V)ᶜ).edgeFinset.card ≤ 8 := by omega
  exact colorable_succ G (S : Set V) indep (small rest)

end W868.IndependentDeletion

#print axioms W868.IndependentDeletion.edge_budget
#print axioms W868.IndependentDeletion.colorable_succ

#print axioms W868.IndependentDeletion.colorable_four_of_five
