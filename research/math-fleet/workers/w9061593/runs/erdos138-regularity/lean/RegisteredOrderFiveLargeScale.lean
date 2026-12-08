import RegisteredLargeIntervalInverse

namespace E138Regularity
open OMA.E138Regularity

/-- Once the true registered singleton length ceases to fit one site, the
ordinary host already pays the large-field requirement in the order-five
paper extraction. The numeric lower bound is in natural log coordinates. -/
theorem large_order_five_host_loglog {k M : ℕ} (hk : k=6 ∨ k=7) (hm : 0<M)
    (large : 1<chapmanGain k 4*(M:ℝ)^chapmanGain k 4) :
    (2:ℝ)^1100 < Real.log (Real.log (M:ℝ)) := by
  let g := chapmanGain k 4
  let E : ℕ := 2^(5+2^14)
  let b := intervalTolerance k / (8*(6:ℝ))
  have shape : g=(1/4)*b^E := by rfl
  have bp : 0<b := by dsimp [b,intervalTolerance]; positivity
  have bh : b≤(2:ℝ)⁻¹ := by
    rcases hk with rfl | rfl <;> norm_num [b,intervalTolerance]
  have gp : 0<g := by rw [shape];positivity
  have gr : g≤((2:ℝ)^E)⁻¹ := by
    have pow := pow_le_pow_left₀ bp.le bh E
    rw [inv_pow] at pow
    calc
      g = (1/4)*b^E := shape
      _ ≤ 1*b^E := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg bp.le E)
      _ ≤ _ := by rwa [one_mul]
  have hi := Real.log_le_log gp gr
  rw [Real.log_inv,Real.log_pow] at hi
  have half : (1/2:ℝ)≤Real.log 2 := by
    have z := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at z
    norm_num at z ⊢
    linarith
  have step : 1101≤5+2^14 := by norm_num
  have small : (2:ℝ)^1101≤(E:ℝ) := by
    exact_mod_cast (show 2^1101≤E from Nat.pow_le_pow_right (by decide) step)
  have full : (2:ℝ)^1100≤ -Real.log g := by
    calc
      (2:ℝ)^1100 = (2:ℝ)^1101*(1/2) := by
        rw [show 1101=1100+1 by decide,pow_succ]
        ring
      _ ≤ (E:ℝ)*Real.log 2 := mul_le_mul small half (by norm_num) (by positivity)
      _ ≤ _ := by linarith only [hi]
  have needed : 1≤ -Real.log g := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans full
  have mr : 0<(M:ℝ) := by exact_mod_cast hm
  change 1<g*(M:ℝ)^g at large
  have growth := Real.log_pos large
  rw [Real.log_mul gp.ne' (Real.rpow_pos_of_pos mr g).ne',Real.log_rpow mr g] at growth
  have above : g⁻¹ < Real.log (M:ℝ) := by
    rw [←one_div]
    apply (div_lt_iff₀ gp).mpr
    nlinarith only [growth,needed]
  have last := Real.log_lt_log (inv_pos.mpr gp) above
  rw [Real.log_inv] at last
  exact full.trans_lt last

end E138Regularity
