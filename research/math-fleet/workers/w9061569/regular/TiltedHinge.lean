import Mathlib

namespace Erdos552

theorem tilted_hinge (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    max 0 (25*s/18-7/18) ≤ 11*s^2/8-3*s^4/8 := by
  have hs2 : s^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1+s by linarith)]
  apply max_le
  · have h := mul_nonneg (sq_nonneg s) (show 0 ≤ 11/8-3*s^2/8 by linarith)
    nlinarith only [h]
  · have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (3*s-2)))
        (show 0 ≤ 3*s+7 by linarith)
    nlinarith only [h]

theorem tilted_derivative_decreasing (p q g : ℝ) (hpq : p ≤ q) (hg : 0 ≤ g) :
    -(11/4)*g*q+(3/8)*g*(6*q^2-4*q^3) ≤
    -(11/4)*g*p+(3/8)*g*(6*p^2-4*p^3) := by
  have h : 0 ≤ 11/4-3/8*(6*(p+q)-4*(p^2+p*q+q^2)) := by
    nlinarith [sq_nonneg (p+q-1), sq_nonneg (p-q)]
  have hh := mul_nonneg (mul_nonneg hg (sub_nonneg.mpr hpq)) h
  nlinarith only [hh]

theorem tilted_derivative_cap (x g : ℝ) (hx : 0 ≤ x) (hxu : x ≤ 1/2)
    (hg : 1 ≤ g) (hgu : g ≤ 143/100) :
    0 ≤ 2*g-25/18+25*x/9-(11/4)*g*(x+1/4)+
      (3/8)*g*(6*(x+1/4)^2-4*(x+1/4)^3) := by
  have h1 := mul_nonneg hx (show 0 ≤ 25/9-61*g/32 by linarith)
  have h2 := mul_nonneg (mul_nonneg (show 0 ≤ g by linarith) (sq_nonneg x))
    (show 0 ≤ 9/8-3*x/2 by linarith)
  have h3 : 0 ≤ 183*g/128-25/18 := by linarith
  nlinarith only [h1,h2,h3]

theorem tilted_quartic_one (x : ℝ) (hx : 0 ≤ x) (hxu : x ≤ 1/2) :
    207/1000 ≤ 1/2-25*x/18+101*x^2/72+3*x^3*(2-x)/8 := by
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
  have hbound : 9*y^2/5-y/375+13/45000 ≤
      1/2-25*x/18+101*x^2/72+3*x^3*(2-x)/8-207/1000 := by
    nlinarith only [he,hc,hq,sq_nonneg y]
  have hpos : 0 ≤ 9*y^2/5-y/375+13/45000 := by
    nlinarith [sq_nonneg (y-1/1350)]
  linarith

theorem tilted_quartic_threshold (x : ℝ) (hx : 0 ≤ x) (hxu : x ≤ 1/2) :
    1/400 ≤ 3/2-143/100+(2*(143/100)-61/18)*x+
      (25/9-11*(143/100)/8)*x^2+3*(143/100)*x^3*(2-x)/8 := by
  let y := x-1/4
  have hyl : -(1/4 : ℝ) ≤ y := by dsimp [y]; linarith
  have hyu : y ≤ 1/4 := by dsimp [y]; linarith
  have hc := mul_nonneg (show 0 ≤ y+1/4 by linarith) (sq_nonneg y)
  have hq := mul_nonneg (sq_nonneg y)
    (mul_nonneg (show 0 ≤ 1/4-y by linarith) (show 0 ≤ 1/4+y by linarith))
  have he : 3/2-143/100+(2*(143/100)-61/18)*x+
      (25/9-11*(143/100)/8)*x^2+3*(143/100)*x^3*(2-x)/8-1/400 =
      -429*y^4/800+429*y^3/800+81493*y^2/57600+569*y/12800+1219/1843200 := by
    dsimp [y]
    ring
  have hbound : 6*y^2/5+569*y/12800+1219/1843200 ≤
      3/2-143/100+(2*(143/100)-61/18)*x+
      (25/9-11*(143/100)/8)*x^2+3*(143/100)*x^3*(2-x)/8-1/400 := by
    nlinarith only [he,hc,hq,sq_nonneg y]
  have hpos : 0 ≤ 6*y^2/5+569*y/12800+1219/1843200 := by
    nlinarith [sq_nonneg (y+569/30720)]
  linarith

theorem tilted_large_one (x : ℝ) (hx : x ≤ 1/2) :
    1/4 ≤ 1/2-2*x+(1/2+x)*(x+1/4) := by
  nlinarith [mul_nonneg (show 0 ≤ 1/2-x by linarith) (show 0 ≤ 3/4-x by linarith)]

theorem tilted_large_threshold (x : ℝ) :
    84/625 ≤ 3/2-143/100-2*x+(143/100-1/2+x)*(x+1/4) := by
  nlinarith [sq_nonneg (x-41/100)]

end Erdos552

#print axioms Erdos552.tilted_hinge
#print axioms Erdos552.tilted_derivative_decreasing
#print axioms Erdos552.tilted_derivative_cap
#print axioms Erdos552.tilted_quartic_one
#print axioms Erdos552.tilted_quartic_threshold
#print axioms Erdos552.tilted_large_one
#print axioms Erdos552.tilted_large_threshold
