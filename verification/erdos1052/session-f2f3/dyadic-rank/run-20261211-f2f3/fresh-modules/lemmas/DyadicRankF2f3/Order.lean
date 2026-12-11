import Init

/-!
# Sorting the dyadic ranks without adding an ordering hypothesis

Formalization: sess-20261211-2242-f2f3.
-/

namespace DyadicRankF2f3

/-- Every finite list of natural ranks has an increasing permutation. -/
theorem ordered_perm (ranks : List Nat) :
    ∃ ordered : List Nat, ordered.Perm ranks ∧
      ordered.Pairwise (fun a b => a ≤ b) := by
  refine ⟨ranks.mergeSort (fun a b => a ≤ b), List.mergeSort_perm _ _, ?_⟩
  have trans : ∀ a b c : Nat, (decide (a ≤ b) = true) →
      (decide (b ≤ c) = true) → (decide (a ≤ c) = true) := by
    intro a b c hab hbc
    simp only [decide_eq_true_eq] at *
    omega
  have total : ∀ a b : Nat, (decide (a ≤ b) || decide (b ≤ a)) = true := by
    intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  simpa only [decide_eq_true_eq] using
    List.pairwise_mergeSort trans total ranks

/-- The sum of natural ranks is unchanged by reordering. -/
theorem sum_eq_of_perm {left right : List Nat} (hp : left.Perm right) :
    left.sum = right.sum := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap a b tail => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end DyadicRankF2f3
