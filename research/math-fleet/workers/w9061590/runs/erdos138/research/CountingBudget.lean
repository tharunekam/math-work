import Mathlib

namespace OMA.E138Counting

/-- The error tolerance in the registered local counting theorem. -/
noncomputable def tolerance (k : ℕ) : ℝ :=
  1 / (4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k)

theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by
  unfold tolerance
  positivity

theorem density_baseline {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (k : ℕ) :
    1 / (2 : ℝ) ^ k ≤ δ ^ k + (1 - δ) ^ k := by
  rw [← one_div_pow]
  have hd : 0 ≤ 1 - δ := by linarith
  by_cases h : 1 / 2 ≤ δ
  · exact (pow_le_pow_left₀ (by norm_num) h k).trans
      (le_add_of_nonneg_right (pow_nonneg hd k))
  · have h' : (1/2 : ℝ) ≤ 1 - δ := by linarith
    exact (pow_le_pow_left₀ (by norm_num) h' k).trans
      (le_add_of_nonneg_left (pow_nonneg hδ k))

theorem combined_error_lt (k : ℕ) (hk : 0 < k) :
    (k : ℝ) ^ 2 * (4 * tolerance k) <
      (1 / (400 * (k : ℝ))) * (1 / (2 : ℝ) ^ k) := by
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  unfold tolerance
  push_cast
  field_simp
  nlinarith [sq_nonneg (k : ℝ), pow_nonneg hK.le 3]

theorem count_positive {k : ℕ} (hk : 0 < k) {δ mass count : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hmass : 1 / (400 * (k : ℝ)) ≤ mass)
    (herr : |count - mass * (δ ^ k + (1 - δ) ^ k)| ≤ (k : ℝ)^2 * (4 * tolerance k)) :
    0 < count := by
  have hbase := density_baseline hδ hδ' k
  have hm₀ : 0 ≤ mass := (by positivity : (0 : ℝ) ≤ 1 / (400 * (k : ℝ))).trans hmass
  have hmain := mul_le_mul hmass hbase (by positivity) hm₀
  have hstrict := (combined_error_lt k hk).trans_le hmain
  linarith [(abs_le.mp herr).1]

end OMA.E138Counting
