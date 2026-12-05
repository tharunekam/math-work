import SubsetRowFields
import Mathlib.Data.Nat.Choose.Basic

namespace W402

theorem subsetWeight_eq_choose (n k : ℕ) : subsetWeight n k = n.choose k := by
  induction k with
  | zero => simp [subsetWeight]
  | succ k ih =>
    rw [subsetWeight,ih,← Nat.choose_succ_right_eq n k]
    exact Nat.mul_div_cancel _ (Nat.zero_lt_succ _)

private theorem skip_coefficient (p k : ℕ) :
    (p+1).choose k * (p+1-k) / (p+1) = p.choose k := by
  rw [← Nat.choose_mul_succ_eq p k]
  exact Nat.mul_div_cancel _ (Nat.zero_lt_succ _)

private theorem take_coefficient (p k : ℕ) :
    (p+1).choose (k+1) * (k+1) / (p+1) = p.choose k := by
  rw [← Nat.add_one_mul_choose_eq p k, Nat.mul_comm (p+1)]
  exact Nat.mul_div_cancel _ (Nat.zero_lt_succ _)

/-- Reference recursion for decoding a rank among the k-element subsets.
The subsets avoiding the largest element form the initial interval. -/
def subsetAtRank : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | p+1, k, rank =>
    if k = 0 then 0
    else if p.choose k ≤ rank then 2^p + subsetAtRank p (k-1) (rank-p.choose k)
    else subsetAtRank p k rank

theorem unrankGraph_eq_subsetAtRank (width k rank : ℕ) :
    unrankGraph width k rank ((width-1).choose k) = subsetAtRank width k rank := by
  induction width generalizing k rank with
  | zero => rfl
  | succ p ih =>
    change unrankGraph (p+1) k rank (p.choose k) = subsetAtRank (p+1) k rank
    rw [unrankGraph,subsetAtRank]
    by_cases empty : k = 0
    · simp only [if_pos empty]
    simp only [if_neg empty]
    by_cases withLast : p.choose k ≤ rank
    · simp only [if_pos withLast]
      apply congrArg (fun x : ℕ => 2^p + x)
      cases p with
      | zero => rfl
      | succ q =>
        cases k with
        | zero => exact (empty rfl).elim
        | succ j =>
          rw [take_coefficient]
          exact ih _ _
    · simp only [if_neg withLast]
      cases p with
      | zero => rfl
      | succ q =>
        rw [skip_coefficient]
        exact ih _ _

end W402
