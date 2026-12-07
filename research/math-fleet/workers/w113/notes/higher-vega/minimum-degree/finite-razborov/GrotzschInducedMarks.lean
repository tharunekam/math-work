import GrotzschMarking

/-! A homomorphism of the eleven marked Grötzsch positions into any triangle-free graph is induced and injective. -/

namespace W113.JinEndpoint

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R2_H2_R2

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem every_nonedge_has_a_common_mark :
    ∀ i j : Fin 11, adjacent i j = false →
      ∃ k : Fin 11, adjacent i k = true ∧ adjacent j k = true := by decide

private theorem distinct_neighbor_rows :
    ∀ i j : Fin 11, i ≠ j → ∃ k : Fin 11, adjacent i k ≠ adjacent j k := by decide

theorem mark_preserves_required_edges {V : Type} (G : SimpleGraph V)
    (v u : Fin 5 → V) (w : V) (hg : marked G v u w) (i j : Fin 11)
    (hij : adjacent i j = true) : G.Adj (mark v u w i) (mark v u w j) := by
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  have h4 := hg 4
  simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4
  fin_cases i <;> fin_cases j
  · exact False.elim ((by decide : adjacent (0 : Fin 11) (0 : Fin 11) ≠ true) hij)
  · exact h0.1
  · exact False.elim ((by decide : adjacent (0 : Fin 11) (2 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (0 : Fin 11) (3 : Fin 11) ≠ true) hij)
  · exact h4.1.symm
  · exact False.elim ((by decide : adjacent (0 : Fin 11) (5 : Fin 11) ≠ true) hij)
  · exact h1.2.2.1.symm
  · exact False.elim ((by decide : adjacent (0 : Fin 11) (7 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (0 : Fin 11) (8 : Fin 11) ≠ true) hij)
  · exact h4.2.1.symm
  · exact False.elim ((by decide : adjacent (0 : Fin 11) (10 : Fin 11) ≠ true) hij)
  · exact h0.1.symm
  · exact False.elim ((by decide : adjacent (1 : Fin 11) (1 : Fin 11) ≠ true) hij)
  · exact h1.1
  · exact False.elim ((by decide : adjacent (1 : Fin 11) (3 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (1 : Fin 11) (4 : Fin 11) ≠ true) hij)
  · exact h0.2.1.symm
  · exact False.elim ((by decide : adjacent (1 : Fin 11) (6 : Fin 11) ≠ true) hij)
  · exact h2.2.2.1.symm
  · exact False.elim ((by decide : adjacent (1 : Fin 11) (8 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (1 : Fin 11) (9 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (1 : Fin 11) (10 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (2 : Fin 11) (0 : Fin 11) ≠ true) hij)
  · exact h1.1.symm
  · exact False.elim ((by decide : adjacent (2 : Fin 11) (2 : Fin 11) ≠ true) hij)
  · exact h2.1
  · exact False.elim ((by decide : adjacent (2 : Fin 11) (4 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (2 : Fin 11) (5 : Fin 11) ≠ true) hij)
  · exact h1.2.1.symm
  · exact False.elim ((by decide : adjacent (2 : Fin 11) (7 : Fin 11) ≠ true) hij)
  · exact h3.2.2.1.symm
  · exact False.elim ((by decide : adjacent (2 : Fin 11) (9 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (2 : Fin 11) (10 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (3 : Fin 11) (0 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (3 : Fin 11) (1 : Fin 11) ≠ true) hij)
  · exact h2.1.symm
  · exact False.elim ((by decide : adjacent (3 : Fin 11) (3 : Fin 11) ≠ true) hij)
  · exact h3.1
  · exact False.elim ((by decide : adjacent (3 : Fin 11) (5 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (3 : Fin 11) (6 : Fin 11) ≠ true) hij)
  · exact h2.2.1.symm
  · exact False.elim ((by decide : adjacent (3 : Fin 11) (8 : Fin 11) ≠ true) hij)
  · exact h4.2.2.1.symm
  · exact False.elim ((by decide : adjacent (3 : Fin 11) (10 : Fin 11) ≠ true) hij)
  · exact h4.1
  · exact False.elim ((by decide : adjacent (4 : Fin 11) (1 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (4 : Fin 11) (2 : Fin 11) ≠ true) hij)
  · exact h3.1.symm
  · exact False.elim ((by decide : adjacent (4 : Fin 11) (4 : Fin 11) ≠ true) hij)
  · exact h0.2.2.1.symm
  · exact False.elim ((by decide : adjacent (4 : Fin 11) (6 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (4 : Fin 11) (7 : Fin 11) ≠ true) hij)
  · exact h3.2.1.symm
  · exact False.elim ((by decide : adjacent (4 : Fin 11) (9 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (4 : Fin 11) (10 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (5 : Fin 11) (0 : Fin 11) ≠ true) hij)
  · exact h0.2.1
  · exact False.elim ((by decide : adjacent (5 : Fin 11) (2 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (5 : Fin 11) (3 : Fin 11) ≠ true) hij)
  · exact h0.2.2.1
  · exact False.elim ((by decide : adjacent (5 : Fin 11) (5 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (5 : Fin 11) (6 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (5 : Fin 11) (7 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (5 : Fin 11) (8 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (5 : Fin 11) (9 : Fin 11) ≠ true) hij)
  · exact h0.2.2.2.symm
  · exact h1.2.2.1
  · exact False.elim ((by decide : adjacent (6 : Fin 11) (1 : Fin 11) ≠ true) hij)
  · exact h1.2.1
  · exact False.elim ((by decide : adjacent (6 : Fin 11) (3 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (6 : Fin 11) (4 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (6 : Fin 11) (5 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (6 : Fin 11) (6 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (6 : Fin 11) (7 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (6 : Fin 11) (8 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (6 : Fin 11) (9 : Fin 11) ≠ true) hij)
  · exact h1.2.2.2.symm
  · exact False.elim ((by decide : adjacent (7 : Fin 11) (0 : Fin 11) ≠ true) hij)
  · exact h2.2.2.1
  · exact False.elim ((by decide : adjacent (7 : Fin 11) (2 : Fin 11) ≠ true) hij)
  · exact h2.2.1
  · exact False.elim ((by decide : adjacent (7 : Fin 11) (4 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (7 : Fin 11) (5 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (7 : Fin 11) (6 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (7 : Fin 11) (7 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (7 : Fin 11) (8 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (7 : Fin 11) (9 : Fin 11) ≠ true) hij)
  · exact h2.2.2.2.symm
  · exact False.elim ((by decide : adjacent (8 : Fin 11) (0 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (8 : Fin 11) (1 : Fin 11) ≠ true) hij)
  · exact h3.2.2.1
  · exact False.elim ((by decide : adjacent (8 : Fin 11) (3 : Fin 11) ≠ true) hij)
  · exact h3.2.1
  · exact False.elim ((by decide : adjacent (8 : Fin 11) (5 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (8 : Fin 11) (6 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (8 : Fin 11) (7 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (8 : Fin 11) (8 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (8 : Fin 11) (9 : Fin 11) ≠ true) hij)
  · exact h3.2.2.2.symm
  · exact h4.2.1
  · exact False.elim ((by decide : adjacent (9 : Fin 11) (1 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (9 : Fin 11) (2 : Fin 11) ≠ true) hij)
  · exact h4.2.2.1
  · exact False.elim ((by decide : adjacent (9 : Fin 11) (4 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (9 : Fin 11) (5 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (9 : Fin 11) (6 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (9 : Fin 11) (7 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (9 : Fin 11) (8 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (9 : Fin 11) (9 : Fin 11) ≠ true) hij)
  · exact h4.2.2.2.symm
  · exact False.elim ((by decide : adjacent (10 : Fin 11) (0 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (10 : Fin 11) (1 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (10 : Fin 11) (2 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (10 : Fin 11) (3 : Fin 11) ≠ true) hij)
  · exact False.elim ((by decide : adjacent (10 : Fin 11) (4 : Fin 11) ≠ true) hij)
  · exact h0.2.2.2
  · exact h1.2.2.2
  · exact h2.2.2.2
  · exact h3.2.2.2
  · exact h4.2.2.2
  · exact False.elim ((by decide : adjacent (10 : Fin 11) (10 : Fin 11) ≠ true) hij)

theorem mark_is_induced {V : Type} (G : SimpleGraph V) (hcf : G.CliqueFree 3)
    (v u : Fin 5 → V) (w : V) (hg : marked G v u w) (i j : Fin 11) :
    G.Adj (mark v u w i) (mark v u w j) ↔ adjacent i j = true := by
  constructor
  · intro he
    cases h : adjacent i j with
    | true => rfl
    | false =>
      obtain ⟨k, hi, hj⟩ := every_nonedge_has_a_common_mark i j h
      have ea := mark_preserves_required_edges G v u w hg i k hi
      have eb := mark_preserves_required_edges G v u w hg j k hj
      exact False.elim (not_adj_both hcf ea.symm eb.symm he)
  · exact mark_preserves_required_edges G v u w hg i j

theorem observed_mark_row {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v u : Fin 5 → V) (w : V) (hg : marked G v u w)
    (i : Fin 11) : observed G v u w (mark v u w i) = adjacent i := by
  funext j
  have he := mark_is_induced G hcf v u w hg i j
  cases h : adjacent i j with
  | true =>
    have e := he.mpr h
    simp [observed, e]
  | false =>
    have e : ¬G.Adj (mark v u w i) (mark v u w j) := by
      intro e
      have both := he.mp e
      simp [h] at both
    simp [observed, e]

theorem marking_injective {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v u : Fin 5 → V) (w : V) (hg : marked G v u w) :
    Function.Injective (mark v u w) := by
  intro i j e
  by_contra h
  obtain ⟨k, different⟩ := distinct_neighbor_rows i j h
  have rows := congrArg (observed G v u w) e
  rw [observed_mark_row G hcf v u w hg i, observed_mark_row G hcf v u w hg j] at rows
  exact different (congrFun rows k)

theorem every_tight_class_is_occupied {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (v u : Fin 5 → V) (w : V)
    (hg : marked G v u w) (i : Fin 11) :
    1 ≤ #(Finset.univ.filter (fun x : V => observed G v u w x = adjacent i)) := by
  classical
  apply Finset.card_pos.mpr
  exact ⟨mark v u w i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, observed_mark_row G hcf v u w hg i⟩⟩

#print axioms mark_is_induced
#print axioms marking_injective
#print axioms every_tight_class_is_occupied
end W113.JinEndpoint
