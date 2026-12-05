import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace A154258.ShortIntervals
open Finset

/-- An incidence budget forces many inputs with matching size above a threshold. -/
theorem many_large_matchings {α : Type*} (S : Finset α) (edges cost matching : α → ℕ)
    (cap threshold count : ℕ)
    (bounded : ∀ i ∈ S, matching i ≤ cap)
    (edge_bound : ∀ i ∈ S, edges i ^ 2 ≤ (2 * matching i) * cost i)
    (budget : 2 * (S.card * threshold + count * cap) * (∑ i ∈ S, cost i)
      < (∑ i ∈ S, edges i) ^ 2) :
    count < (S.filter (fun i => threshold < matching i)).card := by
  classical
  apply Nat.lt_of_not_ge
  intro few
  have point (i : α) (hi : i ∈ S) :
      matching i ≤ threshold + (if threshold < matching i then cap else 0) := by
    by_cases h : threshold < matching i
    · rw [if_pos h]
      exact (bounded i hi).trans (Nat.le_add_left _ _)
    · rw [if_neg h,Nat.add_zero]
      exact Nat.le_of_not_gt h
  have upper : (∑ i ∈ S, matching i) ≤ S.card * threshold + count * cap := by
    calc
      _ ≤ ∑ i ∈ S, (threshold + if threshold < matching i then cap else 0) :=
        sum_le_sum point
      _ = S.card * threshold + (S.filter (fun i => threshold < matching i)).card * cap := by
        rw [sum_add_distrib, ← sum_filter]
        simp
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (f := fun i => 2 * matching i) (g := cost)
    (fun i _ => Nat.zero_le _) (fun i _ => Nat.zero_le _) edge_bound
  rw [← mul_sum] at cs
  exact (Nat.not_lt_of_ge (cs.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)))) budget

end A154258.ShortIntervals
#print axioms A154258.ShortIntervals.many_large_matchings
