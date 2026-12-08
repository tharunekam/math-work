import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped goldenRatio

namespace A154258.SevenProgression

/-- Signed lower Binet terms of one original ordinary-plus-squared Fibonacci shift. -/
noncomputable def binetError (s t : ℕ) : ℝ :=
  -Real.sqrt 5 * ψ^s - 2 * (-1 : ℝ)^t + ψ^(2*t)

/-- Binet's formula for the exact two summands of a genuine eligible shift. -/
theorem binet_original_shift (s t : ℕ) :
    5 * ((Nat.fib s : ℝ) + (Nat.fib t : ℝ)^2) =
      Real.sqrt 5 * φ^s + φ^(2*t) + binetError s t := by
  have root : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have sqfive : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have fib (j : ℕ) : Real.sqrt 5 * (Nat.fib j : ℝ) = φ^j - ψ^j := by
    rw [Real.coe_fib_eq]
    field_simp [root]
  have linear : 5 * (Nat.fib s : ℝ) = Real.sqrt 5 * (φ^s - ψ^s) := calc
    _ = Real.sqrt 5 * (Real.sqrt 5 * (Nat.fib s : ℝ)) := by rw [← mul_assoc, sqfive]
    _ = _ := by rw [fib]
  have mixed : φ^t * ψ^t = (-1 : ℝ)^t := by rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  have squared : 5 * (Nat.fib t : ℝ)^2 = φ^(2*t) - 2 * (-1 : ℝ)^t + ψ^(2*t) := calc
    _ = (Real.sqrt 5 * (Nat.fib t : ℝ))^2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    _ = (φ^t - ψ^t)^2 := by rw [fib]
    _ = _ := by
      rw [Nat.mul_comm 2 t, pow_mul, pow_mul]
      nlinarith only [mixed]
  unfold binetError
  linarith only [linear, squared]

theorem abs_golden_conj_pow (n : ℕ) : |ψ^n| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr
    ⟨Real.neg_one_lt_goldenConj.le, Real.goldenConj_neg.le.trans zero_le_one⟩)

/-- The bound holds at every pair of natural indices, including the small initial rows. -/
theorem abs_binet_error (s t : ℕ) : |binetError s t| ≤ 11 / 2 := by
  have sqrtBound : Real.sqrt 5 ≤ 5 / 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      Real.sqrt_nonneg 5, sq_nonneg (Real.sqrt 5 - 5 / 2)]
  have first : |-(Real.sqrt 5) * ψ^s| ≤ 5 / 2 := calc
    _ = Real.sqrt 5 * |ψ^s| := by rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ Real.sqrt 5 * 1 := mul_le_mul_of_nonneg_left (abs_golden_conj_pow s) (Real.sqrt_nonneg _)
    _ ≤ _ := by simpa using sqrtBound
  have second : |2 * (-1 : ℝ)^t| = 2 := by simp [abs_mul, abs_pow]
  unfold binetError
  calc
    _ ≤ |-(Real.sqrt 5) * ψ^s - 2 * (-1 : ℝ)^t| + |ψ^(2*t)| := abs_add_le _ _
    _ ≤ (|-(Real.sqrt 5) * ψ^s| + |2 * (-1 : ℝ)^t|) + |ψ^(2*t)| :=
      add_le_add_left (abs_sub _ _) _
    _ ≤ _ := by linarith only [first, second, abs_golden_conj_pow (2*t)]

theorem abs_binet_difference (s t u v : ℕ) :
    |binetError s t - binetError u v| ≤ 11 := by
  have h := abs_sub (binetError s t) (binetError u v)
  linarith only [h, abs_binet_error s t, abs_binet_error u v]

end A154258.SevenProgression
