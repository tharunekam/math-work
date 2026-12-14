import Mathlib

namespace Erdos552

theorem tilted_stable_quartic (x : ℝ) (hx : 0 ≤ x) (hxu : x ≤ 1/2) :
    2591/12500+9*(x-2/5-1/1350)^2/5 ≤
      1/2-25*x/18+101*x^2/72+3*x^3*(2-x)/8 := by
  let y := x-2/5
  have hyl : -(2/5 : ℝ) ≤ y := by dsimp [y]; linarith
  have hyu : y ≤ 2/5 := by dsimp [y]; linarith
  have hc := mul_nonneg (show 0 ≤ y+2/5 by linarith) (sq_nonneg y)
  have hq := mul_nonneg (sq_nonneg y)
    (mul_nonneg (show 0 ≤ 2/5-y by linarith) (show 0 ≤ 2/5+y by linarith))
  have he : 1/2-25*x/18+101*x^2/72+3*x^3*(2-x)/8-207/1000 =
      -3*y^4/8+3*y^3/20+3497*y^2/1800-y/375+13/45000 := by
    dsimp [y]
    ring
  have hb : 9*y^2/5-y/375+13/45000 ≤
      1/2-25*x/18+101*x^2/72+3*x^3*(2-x)/8-207/1000 := by
    nlinarith only [he,hc,hq,sq_nonneg y]
  change 2591/12500+9*(y-1/1350)^2/5 ≤ _
  nlinarith only [hb]

theorem tilted_stable_global_derivative (x : ℝ) (hx : 0 ≤ x) (hxu : x ≤ 1/2) :
    47/1152 ≤ 11/18+25*x/9-(11/4)*(x+1/4)+
      (3/8)*(6*(x+1/4)^2-4*(x+1/4)^3) := by
  have h1 := mul_nonneg hx (show 0 ≤ (25/9 : ℝ)-61/32 by norm_num)
  have h2 := mul_nonneg (sq_nonneg x) (show 0 ≤ 9/8-3*x/2 by linarith)
  nlinarith only [h1,h2]

theorem tilted_stable_local_derivative (x p : ℝ) (hx : 19/50 ≤ x)
    (hp : p ≤ 11/25) :
    9/20 ≤ 11/18+25*x/9-(11/4)*p+(3/8)*(6*p^2-4*p^3) := by
  have h := mul_nonneg (sq_nonneg p) (show 0 ≤ 6-4*p by linarith)
  have hh : (9/20 : ℝ) ≤ 11/18+25*x/9-(11/4)*p := by linarith
  nlinarith only [h,hh]

theorem tilted_stable_contact_left (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 7/25) :
    s^2 ≤ 11*s^2/8-3*s^4/8-max 0 (25*s/18-7/18) := by
  rw [max_eq_left (show 25*s/18-7/18 ≤ 0 by linarith)]
  have hs2 : s^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-s by linarith) (show 0 ≤ 1+s by linarith)]
  have h := mul_nonneg (sq_nonneg s) (show 0 ≤ 1-s^2 by linarith)
  nlinarith only [h]

theorem tilted_stable_contact_mid (s : ℝ) (hs : 7/25 ≤ s) (hu : s ≤ 5/6) :
    (7/48)*(s-2/3)^2 ≤ 11*s^2/8-3*s^4/8-max 0 (25*s/18-7/18) := by
  rw [max_eq_right (show 0 ≤ 25*s/18-7/18 by linarith)]
  have h := mul_nonneg (show 0 ≤ 5/6-s by linarith) (show 0 ≤ 3*s+7 by linarith)
  have h1 : 0 ≤ (1-s)*(3*s+7)/8-7/48 := by nlinarith only [h,hs]
  have h2 := mul_nonneg (sq_nonneg (s-2/3)) h1
  nlinarith only [h2]

theorem tilted_stable_contact_right (s : ℝ) (hs : 5/6 ≤ s) (hu : s ≤ 1) :
    (7/48)*(1-s)^2 ≤ 11*s^2/8-3*s^4/8-max 0 (25*s/18-7/18) := by
  rw [max_eq_right (show 0 ≤ 25*s/18-7/18 by linarith)]
  have h := mul_nonneg (show 0 ≤ s-5/6 by linarith) (show 0 ≤ s-1/2 by linarith)
  have h1 : (1-s)/6 ≤ (s-2/3)^2 := by nlinarith only [h,hs]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-s by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (7/8 : ℝ) by norm_num)
  have h4 := mul_nonneg (show 0 ≤ s by linarith)
    (mul_nonneg (show 0 ≤ 1-s by linarith) (sq_nonneg (s-2/3)))
  nlinarith only [h3,h4]

theorem tilted_stable_bad_angle (s : ℝ) (hs : 19/100 ≤ s) (hu : s ≤ 37/100) :
    1/30 ≤ 11*s^2/8-3*s^4/8-max 0 (25*s/18-7/18) := by
  by_cases h : s ≤ 7/25
  · have h1 := tilted_stable_contact_left s (by linarith) h
    have h2 := mul_nonneg (show 0 ≤ s-19/100 by linarith) (show 0 ≤ s+19/100 by linarith)
    nlinarith only [h1,h2]
  · rw [max_eq_right (show 0 ≤ 25*s/18-7/18 by linarith)]
    have h1 : (63/100 : ℝ)*7 ≤ (1-s)*(3*s+7) := by
      calc
        (63/100 : ℝ)*7 ≤ (1-s)*7 := mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
        _ ≤ (1-s)*(3*s+7) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (89/300 : ℝ)^2 ≤ (s-2/3)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 37/100-s by linarith) (show 0 ≤ 2/3-s+89/300 by linarith)]
    have h3 := mul_le_mul h1 h2 (by norm_num : 0 ≤ (89/300 : ℝ)^2)
      (mul_nonneg (show 0 ≤ 1-s by linarith) (show 0 ≤ 3*s+7 by linarith))
    nlinarith only [h3]

theorem tilted_stable_budget (s v b : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (h : s+v+25*b/9 ≤ 9/12500) :
    b ≤ 81/312500 ∧ 30*s+8*v ≤ 27/1250 ∧ 48*s/7 ≤ 108/21875 := by
  constructor
  · linarith
  constructor <;> linarith

end Erdos552

#print axioms Erdos552.tilted_stable_quartic
#print axioms Erdos552.tilted_stable_global_derivative
#print axioms Erdos552.tilted_stable_local_derivative
#print axioms Erdos552.tilted_stable_contact_left
#print axioms Erdos552.tilted_stable_contact_mid
#print axioms Erdos552.tilted_stable_contact_right
#print axioms Erdos552.tilted_stable_bad_angle
#print axioms Erdos552.tilted_stable_budget
