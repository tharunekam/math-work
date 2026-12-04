import Mathlib

namespace OMA.CoinAnalytic489584

/-- Evaluate a finite Laplace sum directly on its cumulative count. The upper
endpoint term is retained, so the formula also applies to a moving cutoff. -/
def weightedPrefix (r : ℝ) (T : ℕ) (B : ℕ → ℝ) : ℝ :=
  (1 - r) * (∑ n ∈ Finset.range T, B n * r ^ n) + B T * r ^ T

theorem weightedPrefix_succ (r : ℝ) (T : ℕ) (B : ℕ → ℝ) :
    weightedPrefix r (T + 1) B =
      weightedPrefix r T B + (B (T + 1) - B T) * r ^ (T + 1) := by
  simp only [weightedPrefix, Finset.sum_range_succ, pow_succ]
  ring

/-- In particular, taking B to be the counts of ordered words of total at
most n recovers their weighted count up to T on the right. -/
theorem weightedPrefix_eq_count_increments (r : ℝ) (T : ℕ) (B : ℕ → ℝ) :
    weightedPrefix r T B =
      B 0 + ∑ n ∈ Finset.range T, (B (n + 1) - B n) * r ^ (n + 1) := by
  induction T with
  | zero => simp [weightedPrefix]
  | succ T ih =>
    rw [weightedPrefix_succ, ih, Finset.sum_range_succ]
    ring

theorem weightedPrefix_affine (r a b : ℝ) (T : ℕ) :
    weightedPrefix r T (fun n => a + b * (n : ℝ)) =
      a + b * ∑ n ∈ Finset.range T, r ^ (n + 1) := by
  induction T with
  | zero => simp [weightedPrefix]
  | succ T ih =>
    rw [weightedPrefix_succ, ih, Finset.sum_range_succ]
    simp only [Nat.cast_succ]
    ring

theorem weightedPrefix_mono {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
    (T : ℕ) {B D : ℕ → ℝ} (h : ∀ n ≤ T, B n ≤ D n) :
    weightedPrefix r T B ≤ weightedPrefix r T D := by
  unfold weightedPrefix
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h₁)
    apply Finset.sum_le_sum
    intro n hn
    exact mul_le_mul_of_nonneg_right (h n (Nat.le_of_lt (Finset.mem_range.mp hn)))
      (pow_nonneg h₀ n)
  · exact mul_le_mul_of_nonneg_right (h T le_rfl) (pow_nonneg h₀ T)

/-- A cumulative error C + ε n incurs at most C plus ε times the elementary
geometric sum. This estimate has no dependence on the cutoff. -/
theorem weightedPrefix_error {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
    (T : ℕ) (B : ℕ → ℝ) (c C ε : ℝ)
    (hB : ∀ n ≤ T, |B n - c * (n : ℝ)| ≤ C + ε * (n : ℝ)) :
    |weightedPrefix r T B - c * ∑ n ∈ Finset.range T, r ^ (n + 1)| ≤
      C + ε * ∑ n ∈ Finset.range T, r ^ (n + 1) := by
  have hl := weightedPrefix_mono h₀ h₁ T
    (B := fun n => -C + (c - ε) * (n : ℝ)) (D := B) (by
      intro n hn
      nlinarith only [(abs_le.mp (hB n hn)).1])
  have hu := weightedPrefix_mono h₀ h₁ T
    (B := B) (D := fun n => C + (c + ε) * (n : ℝ)) (by
      intro n hn
      nlinarith only [(abs_le.mp (hB n hn)).2])
  rw [weightedPrefix_affine] at hl hu
  apply abs_le.mpr
  constructor <;> nlinarith only [hl, hu]

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.weightedPrefix_succ
#print axioms OMA.CoinAnalytic489584.weightedPrefix_eq_count_increments
#print axioms OMA.CoinAnalytic489584.weightedPrefix_affine
#print axioms OMA.CoinAnalytic489584.weightedPrefix_mono
#print axioms OMA.CoinAnalytic489584.weightedPrefix_error
