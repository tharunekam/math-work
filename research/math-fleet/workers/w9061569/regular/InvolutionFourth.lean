import Mathlib

namespace Erdos552

theorem involution_fourth_hinge (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    max 0 (3*s/2-1/2) ≤ 5*s^2/4-125*s^4/512 := by
  have hs2 : s^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ 1+s by linarith)]
  apply max_le
  · have h := mul_nonneg (sq_nonneg s) (show 0 ≤ 5/4-125*s^2/512 by linarith)
    nlinarith only [h]
  · have h := mul_nonneg (sq_nonneg (5*s-4)) (show 0 ≤ 16-8*s-5*s^2 by linarith)
    nlinarith only [h]

theorem involution_fourth_gain_mono (x p : ℝ)
    (hx : 1/3 ≤ x) (hxp : x ≤ p) (hp : p ≤ 1) :
    x^2*(125*x*(2-x)/512-1/8) ≤ p^2*(125*p*(2-p)/512-1/8) := by
  have h1 := mul_nonneg (show 0 ≤ x-1/3 by linarith) (show 0 ≤ 5/3-x by linarith)
  have h2 : 0 ≤ 125*x*(2-x)/512-1/8 := by nlinarith only [h1]
  have h3 := mul_nonneg (sub_nonneg.mpr hxp) (show 0 ≤ 2-p-x by linarith)
  have h4 : 125*x*(2-x)/512-1/8 ≤ 125*p*(2-p)/512-1/8 := by nlinarith only [h3]
  have h5 : x^2 ≤ p^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxp) (show 0 ≤ p+x by linarith)]
  exact mul_le_mul h5 h4 h2 (sq_nonneg p)

theorem involution_fourth_quartic (x : ℝ) (hx : 1/3 ≤ x) (hx' : x ≤ 1/2) :
    51/250 ≤ 1/2-3*x/2+7*x^2/4+125*x^3*(2-x)/512 := by
  let y := x-2/5
  have hyl : -(1/10 : ℝ) ≤ y := by dsimp [y]; linarith
  have hyu : y ≤ 1/10 := by dsimp [y]; linarith
  have hc := mul_nonneg (show 0 ≤ y+1/10 by linarith) (sq_nonneg y)
  have hq := mul_nonneg (sq_nonneg y)
    (mul_nonneg (show 0 ≤ 1/10-y by linarith) (show 0 ≤ 1/10+y by linarith))
  have he : 1/2-3*x/2+7*x^2/4+125*x^3*(2-x)/512-51/250 =
      -125*y^4/512+25*y^3/256+269*y^2/128+23*y/320+1/1000 := by
    dsimp [y]
    ring
  have hbound : 2*y^2+23*y/320+1/1000 ≤
      1/2-3*x/2+7*x^2/4+125*x^3*(2-x)/512-51/250 := by
    nlinarith only [he,hc,hq,sq_nonneg y]
  have hpos : 0 ≤ 2*y^2+23*y/320+1/1000 := by
    nlinarith [sq_nonneg (y+23/1280)]
  linarith

theorem involution_fourth_small (x : ℝ) (hx : x ≤ 1/3) :
    51/250 ≤ 1/5+15*(x-2/5)^2/8 := by
  have h := mul_nonneg (show 0 ≤ 1/3-x by linarith) (show 0 ≤ 7/15-x by linarith)
  nlinarith only [h]

theorem involution_fourth_peak_gap (x : ℝ) (hx : 0 ≤ x) :
    1/18 ≤ 9*(2/9+x/3)^2/8 := by nlinarith [sq_nonneg x]

end Erdos552

#print axioms Erdos552.involution_fourth_hinge
#print axioms Erdos552.involution_fourth_gain_mono
#print axioms Erdos552.involution_fourth_quartic
#print axioms Erdos552.involution_fourth_small
#print axioms Erdos552.involution_fourth_peak_gap
