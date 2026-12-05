import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.RareGraphTuran

open Finset SimpleGraph

theorem edge_partition {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  classical
  have dis : Disjoint G.edgeFinset Gᶜ.edgeFinset :=
    disjoint_edgeFinset.mpr isCompl_compl.disjoint
  have full : (G ⊔ Gᶜ).edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
    edgeFinset_inj.mpr sup_compl_eq_top
  rw [← Finset.card_union_of_disjoint dis, ← edgeFinset_sup, full,
    card_edgeFinset_top_eq_card_choose_two]

theorem doubled_choose (n : ℕ) : n.choose 2 * 2 = n*(n-1) := by
  rw [Nat.choose_two_right]
  exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd

/-- The complement of the balanced m-partite graph on 2m+1 vertices has m+2 edges. -/
theorem odd_turan_cost {m : ℕ} (hm : 1 ≤ m) :
    (turanGraph (2*m+1) m).edgeFinset.card + (m+2) = (2*m+1).choose 2 := by
  classical
  have singleton : (turanGraph 1 m).edgeFinset.card = 0 := by
    have bound := (turanGraph 1 m).card_edgeFinset_le_card_choose_two
    have noPair : (Fintype.card (Fin 1)).choose 2 = 0 := by decide
    rw [noPair] at bound
    exact Nat.eq_zero_of_le_zero bound
  have n : 2*m+1 = (1+m)+m := by omega
  conv_lhs => rw [n, card_edgeFinset_turanGraph_add, card_edgeFinset_turanGraph_add, singleton]
  have allPairs := doubled_choose (2*m+1)
  have parts := doubled_choose m
  have pred : 2*m+1-1 = 2*m := by omega
  rw [pred] at allPairs
  cases m with
  | zero => omega
  | succ q =>
    simp only [Nat.add_one_sub_one] at *
    nlinarith

/-- If at most m+2 pairs are missing, a graph on 2m+1 vertices has an (m+1)-clique
or it is the uniquely extremal complete multipartite graph. -/
theorem odd_boundary {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m) (size : Fintype.card V = 2*m+1)
    (few : Gᶜ.edgeFinset.card ≤ m+2) :
    (∃ K : Finset V, G.IsNClique (m+1) K) ∨
    (Gᶜ.edgeFinset.card = m+2 ∧ Nonempty (G ≃g turanGraph (2*m+1) m)) := by
  classical
  by_cases free : G.CliqueFree (m+1)
  · right
    have max_bound {J : SimpleGraph V} [DecidableRel J.Adj] (h : J.CliqueFree (m+1)) :
        J.edgeFinset.card ≤ (turanGraph (2*m+1) m).edgeFinset.card := by
      rw [card_edgeFinset_turanGraph]
      simpa only [size] using h.card_edgeFinset_le
    have upper := max_bound free
    have total := edge_partition G
    rw [size] at total
    have balance := odd_turan_cost hm
    have eq : G.edgeFinset.card = (turanGraph (2*m+1) m).edgeFinset.card := by omega
    have extremal : G.IsTuranMaximal m := by
      refine ⟨free, ?_⟩
      intro J inst hJ
      rw [eq]
      exact max_bound hJ
    refine ⟨by omega, ?_⟩
    exact (congrArg (fun n : ℕ => Nonempty (G ≃g turanGraph n m)) size).mp
      extremal.nonempty_iso_turanGraph
  · left
    unfold SimpleGraph.CliqueFree at free
    push Not at free
    exact free

theorem odd_core_of_strict {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m) (size : Fintype.card V=2*m+1)
    (few : Gᶜ.edgeFinset.card ≤ m+1) : ∃ K : Finset V, G.IsNClique (m+1) K := by
  rcases odd_boundary G hm size (by omega) with core|⟨full,_⟩
  · exact core
  · omega

end Erdos132.RareGraphTuran
#print axioms Erdos132.RareGraphTuran.edge_partition
#print axioms Erdos132.RareGraphTuran.doubled_choose
#print axioms Erdos132.RareGraphTuran.odd_turan_cost
#print axioms Erdos132.RareGraphTuran.odd_boundary
#print axioms Erdos132.RareGraphTuran.odd_core_of_strict
