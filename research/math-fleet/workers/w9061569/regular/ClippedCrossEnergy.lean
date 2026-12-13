import Mathlib

namespace Erdos552

theorem clipped_cross_ledger (p x b tau gamma excess high low capture : ℝ)
    (hb : b ≤ p*(1/2-x)) (htau : tau = 3/2-2*x)
    (hh : high ≤ b) (hl : low ≤ gamma*(1-p)-capture)
    (hc : gamma*p*(1-p)-4*b ≤ capture)
    (he : excess = tau-high-low) :
    3/2-2*x-gamma*(1-p)+gamma*p*(1-p)-5*p*(1/2-x) ≤ excess := by
  linarith

theorem clipped_cross_small_x (p x excess : ℝ)
    (hx : 0 ≤ x) (hxp : x ≤ p) (hp : p ≤ 1) (hx2 : x ≤ 2/5)
    (h : 1/2-2*x+2*p*x+p*(1-p)/2 ≤ excess) :
    7/50 ≤ excess := by
  have hfac : 0 ≤ 2*x+(1-p-x)/2 := by linarith
  have hprod := mul_nonneg (sub_nonneg.mpr hxp) hfac
  have hsq := mul_nonneg (show 0 ≤ 2/5-x by linarith)
    (show 0 ≤ 3/5-x by linarith)
  nlinarith

theorem clipped_cross_large_x (p x excess : ℝ)
    (hxp : x ≤ p) (hp : p ≤ 1) (hx : 2/5 ≤ x)
    (h : 1/2-2*x+p*(5*x-1/2)-p^2 ≤ excess) :
    7/50 ≤ excess := by
  have hfac : 0 ≤ 4*x-1/2-p := by linarith
  have hprod := mul_nonneg (sub_nonneg.mpr hxp) hfac
  have hsq := mul_nonneg (show 0 ≤ x-2/5 by linarith)
    (show 0 ≤ 4*x-9/10 by linarith)
  nlinarith

theorem clipped_cross_uniform_gap (p x excess : ℝ)
    (hx : 0 ≤ x) (hxp : x ≤ p) (hp : p ≤ 1)
    (h1 : 1/2-2*x+2*p*x+p*(1-p)/2 ≤ excess)
    (h2 : 1/2-2*x+p*(5*x-1/2)-p^2 ≤ excess) :
    7/50 ≤ excess := by
  by_cases h : x ≤ 2/5
  · exact clipped_cross_small_x p x excess hx hxp hp h h1
  · exact clipped_cross_large_x p x excess hxp hp (le_of_lt (lt_of_not_ge h)) h2

end Erdos552

#print axioms Erdos552.clipped_cross_ledger
#print axioms Erdos552.clipped_cross_small_x
#print axioms Erdos552.clipped_cross_large_x
#print axioms Erdos552.clipped_cross_uniform_gap
