import GrotzschPhysical

/-! Natural-number defect accounting for the eleven marked Grötzsch vertices. -/

namespace W113.JinEndpoint

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R2_H2_R2

set_option maxHeartbeats 0

theorem sum_profile_fibres {I V : Type} [Fintype I] [DecidableEq I] (S : Finset V) (f : V → I) (g : I → ℕ) :
    ∑ x ∈ S, g (f x) = ∑ i : I, #(S.filter (fun x => f x = i)) * g i := by
  calc
    _ = ∑ i : I, ∑ x ∈ S.filter (fun x => f x = i), g (f x) :=
      (Finset.sum_fiberwise_of_maps_to (g := f) (s := S) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _) (fun x => g (f x))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ _x ∈ S.filter (fun x => f x = i), g i := by
          exact Finset.sum_congr rfl fun x hx => congrArg g (Finset.mem_filter.mp hx).2
        _ = _ := by simp


/-- The cost of every occupied non-tight profile and every marked degree surplus
is paid from the same integer budget, with all 2,048 Boolean profiles represented. -/
theorem marked_integral_budget {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (v u : Fin 5 → V) (w : V) (hg : marked G v u w)
    (d : ℕ) (hd : ∀ x : V, d ≤ (G.neighborSet x).ncard) :
    (∑ r : Fin 11 → Bool, #(Finset.univ.filter (fun x : V => observed G v u w x = r)) *
      (10 - score r)) +
    3 * (∑ i : Fin 5, ((G.neighborSet (v i)).ncard - d)) +
    2 * (∑ i : Fin 5, ((G.neighborSet (u i)).ncard - d)) +
    4 * ((G.neighborSet w).ncard - d) + 29 * d = 10 * Fintype.card V := by
  classical
  have hsum_eq :
      ∑ x : V,
        (3 * (∑ i : Fin 5, if decide (G.Adj x (v i)) then (1 : ℕ) else 0) +
         2 * (∑ i : Fin 5, if decide (G.Adj x (u i)) then (1 : ℕ) else 0) +
         (if decide (G.Adj x w) then (4 : ℕ) else 0)) =
      3 * (∑ i : Fin 5, (G.neighborSet (v i)).ncard) +
      2 * (∑ i : Fin 5, (G.neighborSet (u i)).ncard) +
      4 * (G.neighborSet w).ncard := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hv : (∑ x : V, ∑ i : Fin 5, if decide (G.Adj x (v i)) then (1 : ℕ) else 0) =
        ∑ i : Fin 5, (G.neighborSet (v i)).ncard := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => sum_adj_eq_neighborSet_ncard G (v i)
    have hu : (∑ x : V, ∑ i : Fin 5, if decide (G.Adj x (u i)) then (1 : ℕ) else 0) =
        ∑ i : Fin 5, (G.neighborSet (u i)).ncard := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => sum_adj_eq_neighborSet_ncard G (u i)
    have hw : (∑ x : V, if decide (G.Adj x w) then (4 : ℕ) else 0) =
        4 * (G.neighborSet w).ncard := by
      rw [← sum_adj_eq_neighborSet_ncard G w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> rfl
    rw [hv, hu, hw]
  have hpoint (x : V) : localScore G v u w x ≤ 10 := by
    unfold localScore
    rw [sum_fin5_bool_toNat (fun i => decide (G.Adj x (v i))),
        sum_fin5_bool_toNat (fun i => decide (G.Adj x (u i))),
        bool_ite4_eq_toNat (decide (G.Adj x w))]
    have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3; have h4 := hg 4
    simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4
    exact grotzsch_core_le
      (decide (G.Adj x (v 0))) (decide (G.Adj x (v 1))) (decide (G.Adj x (v 2)))
      (decide (G.Adj x (v 3))) (decide (G.Adj x (v 4)))
      (decide (G.Adj x (u 0))) (decide (G.Adj x (u 1))) (decide (G.Adj x (u 2)))
      (decide (G.Adj x (u 3))) (decide (G.Adj x (u 4)))
      (decide (G.Adj x w))
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.2.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.2.2.2)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.2.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.2.2.2)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.2.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.2.2.2)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.2.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.2.2.2)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.2.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.2.2.2)
  change (∑ x : V, localScore G v u w x) = _ at hsum_eq
  have paid : (∑ x : V, 10 - localScore G v u w x) +
      (∑ x : V, localScore G v u w x) = 10 * Fintype.card V := by
    calc
      _ = ∑ _x : V, (10 : ℕ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hpoint x)
      _ = _ := by simp [Nat.mul_comm]
  have surplus (g : Fin 5 → V) :
      (∑ i : Fin 5, ((G.neighborSet (g i)).ncard - d)) + 5 * d =
      ∑ i : Fin 5, (G.neighborSet (g i)).ncard := by
    calc
      _ = ∑ i : Fin 5, (((G.neighborSet (g i)).ncard - d) + d) := by
        simp [Finset.sum_add_distrib, Nat.mul_comm]
      _ = _ := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hd (g i))
  have grouped := sum_profile_fibres (Finset.univ : Finset V) (observed G v u w)
    (fun r => 10 - score r)
  rw [← grouped]
  simp only [← localScore_eq]
  have sv := surplus v
  have su := surplus u
  have sw := Nat.sub_add_cancel (hd w)
  omega

#print axioms marked_integral_budget

end W113.JinEndpoint
