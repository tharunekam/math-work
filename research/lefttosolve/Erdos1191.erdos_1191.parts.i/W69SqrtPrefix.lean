import W69Energy

/-! # Harmonic energy from square-root prefix bounds -/

open scoped BigOperators
open Finset

namespace Erdos1191Research

private noncomputable def harmonicSqrtWeight (j : ℕ) : ℝ :=
  1 / (2 * Real.sqrt ((j : ℝ) + 1))

private theorem harmonicSqrtWeight_antitone : Antitone harmonicSqrtWeight := by
  intro i j hij
  have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  unfold harmonicSqrtWeight
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))

private theorem harmonicSqrtWeight_le_increment (j : ℕ) :
    harmonicSqrtWeight j ≤ Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ) := by
  unfold harmonicSqrtWeight
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt ((j : ℝ) + 1))).2
  nlinarith [Real.sq_sqrt (show 0 ≤ (j : ℝ) + 1 by positivity),
    Real.sq_sqrt (show 0 ≤ (j : ℝ) by positivity),
    sq_nonneg (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ))]

private theorem sum_harmonicSqrtWeight_le (k : ℕ) :
    ∑ j ∈ Finset.range k, harmonicSqrtWeight j ≤ Real.sqrt (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [harmonicSqrtWeight_le_increment k]

private theorem harmonicSqrtWeight_sq (j : ℕ) :
    harmonicSqrtWeight j ^ 2 = (1 / 4 : ℝ) * (1 / ((j : ℝ) + 1)) := by
  simp only [harmonicSqrtWeight, div_pow, one_pow, mul_pow,
    Real.sq_sqrt (show 0 ≤ (j : ℝ) + 1 by positivity)]
  field_simp [show (j : ℝ) + 1 ≠ 0 by positivity]
  ring

private theorem sum_scaled_harmonicSqrtWeight_sq (N : ℕ) (c : ℝ) :
    (c ^ 2 / 4) * (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1)) =
      ∑ j ∈ Finset.range N, (c * harmonicSqrtWeight j) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow, harmonicSqrtWeight_sq]
  ring

/-- Uniform square-root prefix lower bounds force harmonic growth of the square energy. -/
theorem sqrt_prefix_harmonic_energy (N : ℕ) (b : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hp : ∀ k ≤ N, c * Real.sqrt (k : ℝ) ≤ ∑ i ∈ Finset.range k, b i) :
    (c ^ 2 / 4) * (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range N, (b j) ^ 2 := by
  rw [sum_scaled_harmonicSqrtWeight_sq]
  apply W69Energy.prefix_square_energy b (fun i => c * harmonicSqrtWeight i) N
  · unfold harmonicSqrtWeight
    positivity
  · intro i _
    exact mul_le_mul_of_nonneg_left (harmonicSqrtWeight_antitone (Nat.le_succ i)) hc
  · intro k hk
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (sum_harmonicSqrtWeight_le k) hc).trans (hp k hk))

end Erdos1191Research
