import Mathlib

namespace Erdos552

theorem clipped_threshold_abs_gap (m s : ℝ) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    (m-s)^2*s^2 ≤ (m^2-s^2)^2 := by
  have h : 0 ≤ m^2+2*m*s := by positivity
  nlinarith [mul_nonneg (sq_nonneg (m-s)) h]

theorem clipped_threshold_ledger (p x b tau excess dist gamma : ℝ)
    (hg : 0 < gamma) (hb : b ≤ p*(1/2-x))
    (htau : tau = 3/2-2*x)
    (hd : dist ≤ gamma*(gamma*(1-p)-tau+excess+2*b))
    (hc : gamma^2*p*(1-p)/2 ≤ dist) :
    3/2-2*x-gamma*(1-p)-2*p*(1/2-x)+gamma/2*p*(1-p) ≤ excess := by
  have hh : gamma * (gamma/2*p*(1-p)) ≤
      gamma*(gamma*(1-p)-tau+excess+2*b) := by nlinarith
  have hh' : gamma/2*p*(1-p) ≤ gamma*(1-p)-tau+excess+2*b := by
    by_contra h
    have hp : 0 < gamma/2*p*(1-p) - (gamma*(1-p)-tau+excess+2*b) := by linarith
    nlinarith [mul_pos hg hp]
  linarith

theorem clipped_threshold_scalar_gap (p x gamma : ℝ)
    (hx : 0 ≤ x) (hxp : x ≤ p) (hp : p ≤ 1)
    (hg1 : 1 ≤ gamma) (hg2 : gamma ≤ 2) :
    (12-8*gamma-gamma^2)/(8*(4-gamma)) ≤
      3/2-2*x-gamma*(1-p)-2*p*(1/2-x)+gamma/2*p*(1-p) := by
  have ha : 0 < 8*(4-gamma) := by linarith
  have hfac : 0 ≤ gamma-1+2*x+gamma/2*(1-p-x) := by
    nlinarith [mul_nonneg (show 0 ≤ 2-gamma/2 by linarith) hx,
      mul_nonneg (show 0 ≤ gamma/2 by linarith) (sub_nonneg.mpr hp)]
  have hdiff := mul_nonneg (sub_nonneg.mpr hxp) hfac
  have hprod := mul_nonneg (le_of_lt ha) hdiff
  apply (div_le_iff₀ ha).2
  nlinarith [sq_nonneg (2*(4-gamma)*x+3*(gamma-2))]

theorem clipped_threshold_negative_x (x gamma : ℝ)
    (hx : x ≤ 0) (hg : gamma ≤ 2) :
    (12-8*gamma-gamma^2)/(8*(4-gamma)) ≤ 3/2-2*x-gamma := by
  have ha : 0 < 8*(4-gamma) := by linarith
  apply (div_le_iff₀ ha).2
  nlinarith [sq_nonneg (3*(gamma-2)),
    mul_nonneg (show 0 ≤ -2*x by linarith) (le_of_lt ha)]

theorem clipped_threshold_at_one :
    (12-8*(1:ℝ)-(1:ℝ)^2)/(8*(4-(1:ℝ))) = 1/8 := by norm_num

end Erdos552

#print axioms Erdos552.clipped_threshold_abs_gap
#print axioms Erdos552.clipped_threshold_ledger
#print axioms Erdos552.clipped_threshold_scalar_gap
#print axioms Erdos552.clipped_threshold_negative_x
#print axioms Erdos552.clipped_threshold_at_one
