import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace W390BinaryDecay

/-- Bernoulli's inequality gives a half-decay block once its length times the
separation parameter reaches one. -/
theorem half_decay {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (B : ℕ) (hB : 1 ≤ (B : ℝ) * ρ) :
    (1 - ρ) ^ B ≤ (1 / 2 : ℝ) := by
  have hleft : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hright : 0 ≤ 1 + ρ := by linarith
  have hproduct : (1 - ρ) * (1 + ρ) ≤ 1 := by
    nlinarith only [sq_nonneg ρ]
  have hpowers : (1 - ρ) ^ B * (1 + ρ) ^ B ≤ 1 := by
    simpa only [mul_pow, one_pow] using
      pow_le_pow_left₀ (mul_nonneg hleft hright) hproduct B
  have hbernoulli : 1 + (B : ℝ) * ρ ≤ (1 + ρ) ^ B :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ρ) B
  have hfactor : (2 : ℝ) ≤ (1 + ρ) ^ B := by
    linarith only [hB, hbernoulli]
  have hscaled := mul_le_mul_of_nonneg_left hfactor (pow_nonneg hleft B)
  linarith only [hpowers, hscaled]

/-- Repeating the half-decay block gives the sampling exponent used in the
four-column packing calculation. -/
theorem sixteen_blocks_decay {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (B L : ℕ) (hB : 1 ≤ (B : ℝ) * ρ) :
    (1 - ρ) ^ (16 * B * L) ≤ (1 / 2 : ℝ) ^ (16 * L) := by
  calc
    (1 - ρ) ^ (16 * B * L) = ((1 - ρ) ^ B) ^ (16 * L) := by
      rw [← pow_mul]
      congr 1
      ring
    _ ≤ (1 / 2 : ℝ) ^ (16 * L) :=
      pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hρ1) B)
        (half_decay hρ hρ1 B hB) (16 * L)

end W390BinaryDecay
