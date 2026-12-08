import RowReplacement

/-! Rooted edge counts for deterministic parity-row replacement. Each discarded
direction contributes exactly half of its possible edges in dimension at least two. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open OMA.R_Erdos86_erdos_86_R2
open MathFleet.W58.AlternatingLayers

namespace MathFleet.W58.RowReplacement

variable {n : ℕ}

/-- A retained undirected edge in direction i is counted at both endpoints. -/
noncomputable def rowMass (H : SimpleGraph (Cube n)) (i : Fin n) : ℕ :=
  ∑ v : Cube n, if H.Adj v (flip v i) then 1 else 0

theorem sum_rowMass (H : SimpleGraph (Cube n)) (hH : H ≤ hypercube n) :
    (∑ i : Fin n, rowMass H i) = 2 * H.edgeSet.ncard :=
  sum_adj_dir_eq_sum_degree H hH

private theorem exists_other (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, i ≠ j := by
  by_cases h : i.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro he
    have hv := congrArg Fin.val he
    change i.val = 1 at hv
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro he
    exact h (congrArg Fin.val he)

/-- A transverse coordinate flip pairs every present parity edge at a rooted
vertex with an absent one. -/
theorem parity_rowMass (hn : 2 ≤ n) (i : Fin n) :
    (∑ v : Cube n, if color v i = 0 then (1 : ℕ) else 0) = 2^(n-1) := by
  obtain ⟨j, hij⟩ := exists_other hn i
  let f : Cube n → ℕ := fun v => if color v i = 0 then 1 else 0
  let e : Cube n ≃ Cube n :=
    ⟨fun v => flip v j, fun v => flip v j, fun v => flip_invol v j, fun v => flip_invol v j⟩
  have hperm : (∑ v : Cube n, f (flip v j)) = ∑ v : Cube n, f v :=
    Equiv.sum_comp e f
  have hpair (v : Cube n) : f v + f (flip v j) = 1 := by
    by_cases h : color v i = 0 <;> simp [f, color_zero_flip v hij, h]
  have htwice : 2 * (∑ v : Cube n, f v) = 2^n := by
    calc
      _ = ∑ v : Cube n, (f v + f (flip v j)) := by
        rw [Finset.sum_add_distrib, hperm, two_mul]
      _ = ∑ _v : Cube n, (1 : ℕ) := Finset.sum_congr rfl (fun v _ => hpair v)
      _ = 2^n := by simp [Cube, Fintype.card_pi]
  have hpow : (2 : ℕ)^n = 2^(n-1)*2 := by
    conv_lhs => rw [show n = (n-1)+1 by omega]
    rw [pow_succ]
  change (∑ v : Cube n, f v) = _
  omega

theorem rowMass_graph (hn : 2 ≤ n) (H : SimpleGraph (Cube n))
    (S : Finset (Fin n)) (i : Fin n) :
    rowMass (graph H S) i = if i ∈ S then rowMass H i else 2^(n-1) := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    unfold rowMass
    apply Finset.sum_congr rfl
    intro v _
    rw [kept_adj H S v hi]
  · rw [if_neg hi, ← parity_rowMass hn i]
    unfold rowMass
    apply Finset.sum_congr rfl
    intro v _
    rw [replaced_adj H S v hi]
    by_cases hz : color v i = 0 <;> simp [hz]

/-- Exact contribution of retained and replaced directions to the canonical
undirected edge count. The input graph may be any graph on cube vertices. -/
theorem edge_count_graph (hn : 2 ≤ n) (H : SimpleGraph (Cube n)) (S : Finset (Fin n)) :
    2 * (graph H S).edgeSet.ncard =
      ∑ i : Fin n, if i ∈ S then rowMass H i else 2^(n-1) := by
  rw [← sum_rowMass _ (graph_le H S)]
  exact Finset.sum_congr rfl (fun i _ => rowMass_graph hn H S i)

end MathFleet.W58.RowReplacement

#print axioms MathFleet.W58.RowReplacement.parity_rowMass
#print axioms MathFleet.W58.RowReplacement.edge_count_graph
