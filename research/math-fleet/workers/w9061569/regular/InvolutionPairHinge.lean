import Mathlib

namespace Erdos552

theorem involution_pair_hinge (s : ℝ) :
    max 0 (3*s/2-1/2) ≤ 9*s^2/8 := by
  apply max_le
  · positivity
  · nlinarith [sq_nonneg (3*s-2)]

theorem involution_pair_monotone (gamma x p k : ℝ)
    (hg : 0 ≤ gamma) (hxp : x ≤ p) (hpk : p ≤ k)
    (hk : 9*gamma/4*k = 2*gamma-3/2+3*x) :
    (2*gamma-3/2+3*x)*x-9*gamma/8*x^2 ≤
      (2*gamma-3/2+3*x)*p-9*gamma/8*p^2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hxp)
    (show 0 ≤ 2*k-p-x by linarith)
  have h2 := mul_nonneg hg h1
  have he : ((2*gamma-3/2+3*x)*p-9*gamma/8*p^2)-
      ((2*gamma-3/2+3*x)*x-9*gamma/8*x^2) =
      9*gamma/8*((p-x)*(2*k-p-x)) := by
    linear_combination -(p-x)*hk
  linarith [show 0 ≤ gamma*((p-x)*(2*k-p-x)) from h2]

theorem involution_pair_peak (gamma x k : ℝ)
    (hx : x ≤ 1/2) (hk0 : 0 ≤ k)
    (hk : 9*gamma/4*k = 2*gamma-3/2+3*x) :
    (2*gamma-3/2+3*x)*k-9*gamma/8*k^2 ≤ (gamma-1/2+x)*k := by
  have h1 := mul_nonneg hk0 (show 0 ≤ 1/4-x/2 by linarith)
  have he : (gamma-1/2+x)*k-
      ((2*gamma-3/2+3*x)*k-9*gamma/8*k^2) = k*(1/4-x/2) := by
    linear_combination k/2*hk
  linarith

theorem involution_pair_budget (gamma x p k energy : ℝ)
    (hg : 1 ≤ gamma) (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hxp : x ≤ p) (hxk : x ≤ k)
    (hk : 9*gamma/4*k = 2*gamma-3/2+3*x)
    (hpair : 3/2-gamma-2*x+(2*gamma-3/2+3*x)*p-9*gamma/8*p^2 ≤ energy)
    (htriv : 3/2-gamma-2*x+(gamma-1/2+x)*p ≤ energy) :
    3/2-gamma+(2*gamma-7/2)*x+(3-9*gamma/8)*x^2 ≤ energy := by
  by_cases h : p ≤ k
  · have hm := involution_pair_monotone gamma x p k (by linarith) hxp h hk
    linarith only [hm,hpair]
  · have hm := involution_pair_monotone gamma x k k (by linarith) hxk le_rfl hk
    have hpeak := involution_pair_peak gamma x k hx' (le_trans hx hxk) hk
    have hpos := mul_nonneg (show 0 ≤ gamma-1/2+x by linarith)
      (show 0 ≤ p-k by linarith)
    nlinarith only [hm,hpeak,hpos,htriv]

theorem involution_pair_square (gamma x : ℝ) :
    4*(3-9*gamma/8)*
      ((3/2-gamma+(2*gamma-7/2)*x+(3-9*gamma/8)*x^2)-(3/2-gamma))+
      (7/2-2*gamma)^2 =
      (2*(3-9*gamma/8)*x-(7/2-2*gamma))^2 := by ring

theorem involution_pair_one (x : ℝ) :
    (1/5 : ℝ) ≤ 3/2-1+(2*1-7/2)*x+(3-9*1/8)*x^2 := by
  nlinarith [sq_nonneg (x-2/5)]

theorem involution_pair_seven_fifths (x : ℝ) :
    (4/285 : ℝ) ≤ 3/2-7/5+(2*(7/5)-7/2)*x+(3-9*(7/5)/8)*x^2 := by
  nlinarith [sq_nonneg (x-14/57)]

end Erdos552

#print axioms Erdos552.involution_pair_hinge
#print axioms Erdos552.involution_pair_monotone
#print axioms Erdos552.involution_pair_peak
#print axioms Erdos552.involution_pair_budget
#print axioms Erdos552.involution_pair_square
#print axioms Erdos552.involution_pair_one
#print axioms Erdos552.involution_pair_seven_fifths
