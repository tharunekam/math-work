import Mathlib

namespace Fleet687.ClassicalPairs
open Finset

private theorem square_tail (u : ℕ → ℂ) {K : ℕ} (hK : 0<K)
    {L : ℝ} (hL : 0 ≤ L) (bound : ∀ n, ‖u n‖ ≤ L/((n:ℝ)+K+1)^2) :
    Summable u ∧ ‖∑' n, u n‖ ≤ L/K := by
  have k : 0<(K:ℝ) := by exact_mod_cast hK
  have partialBound (n : ℕ) :
      ∑ j ∈ range n, ‖u j‖ ≤ L/K-L/((n:ℝ)+K) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.cast_succ]
      let z := (n:ℝ)+K
      have zp : 0<z := by dsimp [z]; positivity
      have step : L/(z+1)^2 ≤ L/z-L/(z+1) := by
        have eq : L/z-L/(z+1)=L/(z*(z+1)) := by
          field_simp [zp.ne',(by linarith : z+1 ≠ 0)] <;> ring
        rw [eq]
        exact div_le_div_of_nonneg_left hL (by positivity) (by nlinarith)
      have hu : ‖u n‖ ≤ L/z-L/(z+1) := (bound n).trans step
      rw [show (n:ℝ)+1+K=z+1 by dsimp [z]; ring]
      change ∑ j ∈ range n, ‖u j‖ ≤ L/K-L/z at ih
      linarith
  have bd (n : ℕ) : ∑ j ∈ range n, ‖u j‖ ≤ L/K := by
    exact (partialBound n).trans (sub_le_self _ (div_nonneg hL (by positivity)))
  have sums := summable_of_sum_range_le (fun n ↦ norm_nonneg (u n)) bd
  exact ⟨sums.of_norm,(norm_tsum_le_tsum_norm sums).trans
    (Real.tsum_le_of_sum_range_le (fun n ↦ norm_nonneg (u n)) bd)⟩

/-- The symmetric finite truncation of an even bilateral series leaves a
uniform error of at most twice the reciprocal-square tail constant over K. -/
theorem even_series_truncation (v : ℤ → ℂ) (even : ∀ k, v (-k)=v k)
    {K : ℕ} (hK : 0<K) {L : ℝ} (hL : 0 ≤ L)
    (bound : ∀ n : ℕ, K<n → ‖v n‖ ≤ L/(n:ℝ)^2) :
    Summable v ∧
      ‖(∑' k, v k) - (v 0+2*∑ n ∈ range K, v ((n:ℤ)+1))‖ ≤ 2*L/K := by
  let q := fun n:ℕ ↦ v ((n:ℤ)+1)
  have tail := square_tail (fun n ↦ q (n+K)) hK hL (fun n ↦ by
    simpa only [q,Nat.cast_add,Nat.cast_one,Nat.cast_succ] using bound (n+K+1) (by omega))
  have sq : Summable q := (summable_nat_add_iff K).mp tail.1
  have sp : Summable (fun n:ℕ ↦ v n) := (summable_nat_add_iff 1).mp (by simpa [q] using sq)
  have sn : Summable (fun n:ℕ ↦ v (-(n+1))) := by simpa only [even] using sq
  refine ⟨Summable.of_nat_of_neg_add_one sp sn,?_⟩
  have total : (∑' k:ℤ, v k)=v 0+2*∑' n, q n := by
    rw [tsum_of_nat_of_neg_add_one sp sn,sp.tsum_eq_zero_add]
    simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,even,q]
    ring
  have split := sq.sum_add_tsum_nat_add K
  rw [total,←split]
  have same : v 0+2*((∑ i ∈ range K, q i)+∑' i, q (i+K)) -
      (v 0+2*∑ i ∈ range K, q i) = 2 * ∑' i, q (i+K) := by ring
  change ‖v 0+2*((∑ i ∈ range K, q i)+∑' i, q (i+K)) -
      (v 0+2*∑ i ∈ range K, q i)‖ ≤ _
  rw [same,norm_mul]
  norm_num
  linarith [tail.2]

#print axioms even_series_truncation
end Fleet687.ClassicalPairs
