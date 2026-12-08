import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The triangular prime-window estimate at exponent 21/40

The error terms are those of Dian Chen's three-point explicit formula. Writing the
left endpoint as `m^80` makes the full window `m^42` and allows all error comparisons
to use integral powers of `m`. This module only uses Mathlib.
-/

namespace Fleet687.Triangle

open Real

set_option maxHeartbeats 4000000 in
/-- The combined zero, prime-power, and contour losses are smaller than the
triangular main term, uniformly from the displayed explicit threshold. -/
theorem budget {m b h T : ℝ} (hm : 100000 ≤ m) (hb : b = m ^ 80 + m ^ 42)
    (hh : h = m ^ 42 / 2) (ht : T = m ^ 38) :
    (h ^ 2 / sqrt (m ^ 80)) * ((16 / 5) * T * log T + (11 / 5) * T) +
      (4 * b ^ (3 / 2 : ℝ)) * (((32 / 5) * log T + 54 / 5) / T) +
      h * (2 * sqrt b * log b) +
      (128 * 87 : ℝ) / (2 * π) * b ^ (3 / 4 : ℝ) + h ^ 2 / 60 < h ^ 2 := by
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have mono {i j : ℕ} (hij : i ≤ j) : m ^ i ≤ m ^ j := pow_le_pow_right₀ hm1 hij
  have hb1 : 1 ≤ b := by
    rw [hb]
    linarith only [show 1 ≤ m ^ 80 from one_le_pow₀ hm1, show 0 ≤ m ^ 42 by positivity]
  have hb0 : 0 < b := by linarith
  have hbhi : b ≤ 2 * m ^ 80 := by
    rw [hb]
    linarith only [mono (by decide : 42 ≤ 80)]
  have hT1 : 1 ≤ T := by rw [ht]; exact one_le_pow₀ hm1
  have hT0 : 0 < T := by linarith
  have hlogm : log m ≤ m := by linarith only [log_le_sub_one_of_pos hm0]
  have hlogT : log T ≤ 38 * m := by
    rw [ht, log_pow]
    norm_num <;> linarith
  have hlogb : log b ≤ 81 * m := by
    calc
      _ ≤ log (2 * m ^ 80) := log_le_log hb0 hbhi
      _ = log 2 + 80 * log m := by rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 80 hm0.ne'), log_pow]; norm_num
      _ ≤ _ := by linarith only [hlogm, hm1, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hloga : 0 ≤ log T := log_nonneg hT1
  have hlogb0 : 0 ≤ log b := log_nonneg hb1
  have hroot : sqrt (m ^ 80) = m ^ 40 := by
    rw [show m ^ 80 = (m ^ 40) ^ 2 by ring, sqrt_sq (by positivity : 0 ≤ m ^ 40)]
  have hrootb : sqrt b ≤ 2 * m ^ 40 := by
    rw [← sqrt_sq (show 0 ≤ 2 * m ^ 40 by positivity)]
    exact sqrt_le_sqrt (by nlinarith only [hbhi, show 0 ≤ m ^ 80 by positivity])
  have hpowb : b ^ (3 / 2 : ℝ) ≤ 4 * m ^ 120 := by
    calc
      _ = b * sqrt b := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hb0, rpow_one, ← sqrt_eq_rpow]
      _ ≤ (2 * m ^ 80) * (2 * m ^ 40) :=
        mul_le_mul hbhi hrootb (sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hhead : (h ^ 2 / sqrt (m ^ 80)) * ((16 / 5) * T * log T + (11 / 5) * T) ≤
      31 * m ^ 83 := by
    rw [hroot]
    calc
      _ ≤ (h ^ 2 / m ^ 40) * ((16 / 5) * T * (38 * m) + (11 / 5) * T) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add_right (mul_le_mul_of_nonneg_left hlogT (by positivity)) _
      _ = (152 / 5) * m ^ 83 + (11 / 20) * m ^ 82 := by
        rw [hh, ht]
        field_simp [hm0.ne'] <;> ring
      _ ≤ _ := by linarith only [mono (by decide : 82 ≤ 83), show 0 ≤ m ^ 83 by positivity]
  have htail : (4 * b ^ (3 / 2 : ℝ)) * (((32 / 5) * log T + 54 / 5) / T) ≤
      4064 * m ^ 83 := by
    calc
      _ ≤ (4 * (4 * m ^ 120)) * (((32 / 5) * (38 * m) + 54 / 5) / T) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpowb (by norm_num)) _ (by positivity) (by positivity)
        exact div_le_div_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_left hlogT (by norm_num)) _) hT0.le
      _ = (19456 / 5) * m ^ 83 + (864 / 5) * m ^ 82 := by
        rw [ht]
        field_simp [hm0.ne'] <;> ring
      _ ≤ _ := by linarith only [mono (by decide : 82 ≤ 83)]
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  have hpower : h * (2 * sqrt b * log b) ≤ 162 * m ^ 83 := by
    calc
      _ ≤ h * (2 * (2 * m ^ 40) * (81 * m)) := by
        apply mul_le_mul_of_nonneg_left _ hh0
        exact mul_le_mul (mul_le_mul_of_nonneg_left hrootb (by norm_num)) hlogb hlogb0 (by positivity)
      _ = _ := by rw [hh]; ring
  have coeff : (128 * 87 : ℝ) / (2 * π) ≤ 2000 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [pi_gt_three]
  have hvert : (128 * 87 : ℝ) / (2 * π) * b ^ (3 / 4 : ℝ) ≤ 4000 * m ^ 80 := by
    have hr : b ^ (3 / 4 : ℝ) ≤ b := by
      simpa using rpow_le_rpow_of_exponent_le hb1 (by norm_num : (3 : ℝ) / 4 ≤ 1)
    calc
      _ ≤ 2000 * b := mul_le_mul coeff hr (rpow_nonneg hb0.le _) (by norm_num)
      _ ≤ 2000 * (2 * m ^ 80) := mul_le_mul_of_nonneg_left hbhi (by norm_num)
      _ = _ := by ring
  have absorb := mul_le_mul_of_nonneg_right hm (show 0 ≤ m ^ 83 by positivity)
  have positive : 0 < m ^ 83 := by positivity
  rw [hh] at hhead hpower ⊢
  nlinarith only [hhead, htail, hpower, hvert, absorb, positive, mono (by decide : 80 ≤ 83)]

end Fleet687.Triangle

#print axioms Fleet687.Triangle.budget
