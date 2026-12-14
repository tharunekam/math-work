import Mathlib

namespace Erdos552

theorem signed_hinge_below (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1) :
    (19*s/10-9*s^3/10)^2 ≤ (8/3)*(11*s^2/8-3*s^4/8) := by
  have hsq : s^2 ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-s by linarith) (show 0 ≤ 1+s by linarith)]
  have h1 := mul_nonneg (sq_nonneg s) (show 0 ≤ 1-s^2 by linarith)
  have h2 : 0 ≤ 17/300+(161/100)*s^2+(81/100)*(s^2*(1-s^2)) := by
    linarith only [sq_nonneg s,h1]
  have h3 := mul_nonneg (sq_nonneg s) h2
  nlinarith only [h3]

theorem signed_hinge_above (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1) :
    (1-(19*s/10-9*s^3/10))^2 ≤
      (8/3)*(11*s^2/8-3*s^4/8-(25*s/18-7/18)) := by
  have h1 : 0 ≤ 162*s^3/25+378*s^2/25+22*s/5+2/3 := by positivity
  have h2 := mul_nonneg (show 0 ≤ 1-s by linarith) (sq_nonneg (3*s-2))
  have h3 := mul_nonneg h2 h1
  nlinarith only [h3]

theorem signed_hinge_pointwise (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1) :
    ((if 7/25 < s then 1 else 0) - (19*s/10-9*s^3/10))^2 ≤
      (8/3)*(11*s^2/8-3*s^4/8-max 0 (25*s/18-7/18)) := by
  by_cases h : 7/25 < s
  · rw [if_pos h, max_eq_right (show 0 ≤ 25*s/18-7/18 by linarith)]
    exact signed_hinge_above s hs hu
  · rw [if_neg h, max_eq_left (show 25*s/18-7/18 ≤ 0 by linarith)]
    have hh := signed_hinge_below s hs hu
    nlinarith only [hh]

theorem signed_hinge_near_optimal (z e p : ℝ)
    (hz : 0 ≤ z) (he : 0 ≤ e) (hp : 0 ≤ p)
    (hpu : p ≤ 423/1000) (heu : e ≤ 9/12500)
    (h : z^2 ≤ (8/3)*p*e) :
    z ≤ 29/1000 := by
  have h1 := mul_le_mul_of_nonneg_right hpu he
  have h2 := mul_le_mul_of_nonneg_left heu (show 0 ≤ (423/1000 : ℝ) by norm_num)
  by_contra! hn
  have h3 := mul_nonneg (show 0 ≤ z-29/1000 by linarith)
    (show 0 ≤ z+29/1000 by linarith)
  nlinarith only [h,h1,h2,h3]

theorem signed_hinge_count_bounds (t z e hp hn lp ln : ℝ)
    (ht : 9/20 ≤ t) (htu : t ≤ 6659/12500)
    (hz : |z| ≤ 9/250) (he : e ≤ 1125/164836)
    (hhp : (t+z)/2 ≤ hp+4*e) (hhn : (t-z)/2 ≤ hn+4*e)
    (hlp : (1-t-z)/2 ≤ lp+4*e) (hln : (1-t+z)/2 ≤ ln+4*e) :
    179/1000 ≤ hp ∧ 179/1000 ≤ hn ∧ 188/1000 ≤ lp ∧ 188/1000 ≤ ln := by
  have hz1 := (abs_le.mp hz).1
  have hz2 := (abs_le.mp hz).2
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem signed_hinge_skew_budget (z e : ℝ)
    (hz : 0 ≤ z) (he : 0 ≤ e) (heu : e ≤ 9/1000)
    (h : z^2 ≤ (8/3)*e) :
    z+e/(41209/390625) < 1/4 := by
  have hz' : z ≤ 31/200 := by
    by_contra! hn
    have h1 := mul_nonneg (show 0 ≤ z-31/200 by linarith)
      (show 0 ≤ z+31/200 by linarith)
    nlinarith only [h,heu,h1]
  linarith

end Erdos552

#print axioms Erdos552.signed_hinge_below
#print axioms Erdos552.signed_hinge_above
#print axioms Erdos552.signed_hinge_pointwise
#print axioms Erdos552.signed_hinge_near_optimal
#print axioms Erdos552.signed_hinge_count_bounds
#print axioms Erdos552.signed_hinge_skew_budget
