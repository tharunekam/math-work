import Mathlib

namespace W10RatioResearch

-- Research only: an additive budget for long-window jumps of a monotone sequence.
theorem sum_increments (a : ℕ → ℝ) (s n : ℕ) :
    (∑ i ∈ Finset.range n, (a (s + i + 1) - a (s + i))) =
      a (s + n) - a s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.add_succ]
    ring

theorem sum_window_le (a : ℕ → ℝ) (ha : Monotone a) (s n l : ℕ) :
    (∑ i ∈ Finset.range n, (a (s + i + l) - a (s + i))) ≤
      (l : ℝ) * (a (s + n + l) - a s) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hadd :
        (∑ i ∈ Finset.range n, (a (s + i + (l + 1)) - a (s + i))) =
          (∑ i ∈ Finset.range n, (a (s + i + l) - a (s + i))) +
          (∑ i ∈ Finset.range n, (a (s + l + i + 1) - a (s + l + i))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show s + i + (l + 1) = s + l + i + 1 by omega,
        show s + i + l = s + l + i by omega]
      ring
    have h1 : a (s + n + l) ≤ a (s + n + (l + 1)) := ha (by omega)
    have h2 : a (s + l + n) ≤ a (s + n + (l + 1)) := ha (by omega)
    have h3 : a s ≤ a (s + l) := ha (by omega)
    have hscale := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 (a s))
      (show (0 : ℝ) ≤ (l : ℝ) by positivity)
    calc
      _ = (∑ i ∈ Finset.range n, (a (s + i + l) - a (s + i))) +
          (a (s + l + n) - a (s + l)) := by
        rw [hadd, sum_increments a (s + l) n]
      _ ≤ (l : ℝ) * (a (s + n + (l + 1)) - a s) +
          (a (s + n + (l + 1)) - a s) :=
        add_le_add (ih.trans hscale) (sub_le_sub h2 h3)
      _ = _ := by push_cast; ring

theorem window_jump_budget (a : ℕ → ℝ) (ha : Monotone a)
    (s n l : ℕ) (d : ℝ) (J : Finset ℕ) (hJ : J ⊆ Finset.range n)
    (hj : ∀ i ∈ J, d ≤ a (s + i + l) - a (s + i)) :
    d * (J.card : ℝ) ≤ (l : ℝ) * (a (s + n + l) - a s) := by
  calc
    d * (J.card : ℝ) = ∑ i ∈ J, d := by simp [mul_comm]
    _ ≤ ∑ i ∈ J, (a (s + i + l) - a (s + i)) := Finset.sum_le_sum hj
    _ ≤ ∑ i ∈ Finset.range n, (a (s + i + l) - a (s + i)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hJ
      intro i hi hnot
      exact sub_nonneg.mpr (ha (by omega))
    _ ≤ _ := sum_window_le a ha s n l

end W10RatioResearch
