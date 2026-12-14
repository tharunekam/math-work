import Mathlib

namespace Erdos552

theorem signed_integer_nearest (r a : ℝ) (hr : 0 ≤ r) (hra : r ≤ a) :
    4*r^2 ≤ 4*a^2 := by
  nlinarith only [mul_nonneg (show 0 ≤ a-r by linarith) (show 0 ≤ a+r by linarith)]

theorem signed_integer_near_gap (r a : ℝ) (hr : 0 ≤ r) (hra : r ≤ a)
    (ha : a ≤ 1/2) (k : ℤ) (hk : k ≠ 0) :
    4*(1-a)^2 ≤ 4*((k : ℝ)-r)^2 := by
  by_cases hp : 1 ≤ k
  · have hp' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp
    have h1 := mul_nonneg (show 0 ≤ (k : ℝ)-r-(1-a) by linarith)
      (show 0 ≤ (k : ℝ)-r+(1-a) by linarith)
    nlinarith only [h1]
  · have hn : k ≤ -1 := by omega
    have hn' : (k : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hn
    have h1 := mul_nonneg (show 0 ≤ r-(k : ℝ)-(1-a) by linarith)
      (show 0 ≤ r-(k : ℝ)+(1-a) by linarith)
    nlinarith only [h1]

theorem signed_integer_far_gap (r a : ℝ) (ha : 0 ≤ a) (har : a < r)
    (hr : r ≤ 1/2) (k : ℤ) :
    4*a^2 < 4*((k : ℝ)-r)^2 := by
  by_cases hn : k ≤ 0
  · have hn' : (k : ℝ) ≤ 0 := by exact_mod_cast hn
    have h1 := mul_pos (show 0 < r-(k : ℝ)-a by linarith)
      (show 0 < r-(k : ℝ)+a by linarith)
    nlinarith only [h1]
  · have hp : 1 ≤ k := by omega
    have hp' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp
    have h1 := mul_pos (show 0 < (k : ℝ)-r-a by linarith)
      (show 0 < (k : ℝ)-r+a by linarith)
    nlinarith only [h1]

theorem signed_integer_narrow_counts (t z e i : ℝ)
    (ht : 9/20 ≤ t) (htu : t ≤ 6659/12500)
    (hz : |z| ≤ 9/250) (he : e ≤ 1125/164836)
    (hi : i ≤ 416/4125) :
    341/1000 ≤ t-(8/7)*e-i ∧
    341/1000 ≤ 1-t-16*e ∧
    98/1000 ≤ (t+z)/2-(8/7)*e-i ∧
    98/1000 ≤ (t-z)/2-(8/7)*e-i ∧
    98/1000 ≤ (1-t-z)/2-16*e ∧
    98/1000 ≤ (1-t+z)/2-16*e := by
  have hz1 := (abs_le.mp hz).1
  have hz2 := (abs_le.mp hz).2
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem signed_integer_wide_stability (x : ℝ)
    (h : (9/5)*(x-2/5-1/1350)^2 ≤ 34/12500) :
    361/1000 ≤ x ∧ x ≤ 11/25 := by
  constructor
  · by_contra! hn
    have h1 := mul_nonneg (show 0 ≤ 361/1000-x by linarith)
      (show 0 ≤ 2*(2/5+1/1350)-x-361/1000 by linarith)
    nlinarith only [h,h1]
  · by_contra! hn
    have h1 := mul_nonneg (show 0 ≤ x-11/25 by linarith)
      (show 0 ≤ x+11/25-2*(2/5+1/1350) by linarith)
    nlinarith only [h,h1]

theorem signed_integer_wide_counts (t e i : ℝ)
    (ht : 41/100 ≤ t) (htu : t ≤ 3567/6250)
    (he : e ≤ 2125/82418) (hi : i ≤ (21/100)/(4061/2500)) :
    1/4 ≤ 1-t-e/(361/2500) ∧
    1/4 ≤ t-e/(17/20)-i := by
  constructor <;> linarith

theorem signed_integer_costs (i j : ℝ)
    (hi : (33/16)*i ≤ 26/125) (hj : (4061/2500)*j ≤ 21/100) :
    i ≤ 416/4125 ∧ j ≤ (21/100)/(4061/2500) := by
  constructor <;> linarith

end Erdos552

#print axioms Erdos552.signed_integer_nearest
#print axioms Erdos552.signed_integer_near_gap
#print axioms Erdos552.signed_integer_far_gap
#print axioms Erdos552.signed_integer_narrow_counts
#print axioms Erdos552.signed_integer_wide_stability
#print axioms Erdos552.signed_integer_wide_counts
#print axioms Erdos552.signed_integer_costs
