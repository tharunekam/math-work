import Mathlib

namespace Erdos552

theorem submacro_pair_third (x y : ℝ) :
    2*(x^3+y^3)=3*(x+y)*(x*x+y*y)-(x+y)^3 := by ring

theorem submacro_pair_fourth (x y : ℝ) :
    2*(x^4+y^4)=(x*x+y*y)^2+2*(x+y)^2*(x*x+y*y)-(x+y)^4 := by ring

theorem submacro_pair_fifth (x y : ℝ) :
    4*(x^5+y^5)=5*(x+y)*(x*x+y*y)^2-(x+y)^5 := by ring

theorem submacro_principal_coefficient (alpha x : ℝ) :
    (5*alpha^2-alpha+1)-2*(x+3*alpha/2+2*alpha+alpha^2)
      +2*(1/2+alpha)+(1/4+2*x+alpha)
      =3*alpha^2-5*alpha+9/4 := by ring

theorem submacro_positive_offset (a B y : ℝ)
    (ha : 1≤a) (hB : 1≤B)
    (hf : y^2/2=2-a*(1/2+2*B)) : False := by
  have h := mul_nonneg (show 0≤a by linarith) (show 0≤B-1 by linarith)
  nlinarith only [hf,h,ha,sq_nonneg y]

theorem submacro_zero_offset (a alpha y : ℝ)
    (ha : 1≤a) (hal : alpha≤1/2) (hy : 0≤y)
    (hs : y=2-a*(1-alpha))
    (hf : y^2/2=2-a/2)
    (ht : 2*alpha≤1/2+3*y/2) : False := by
  have h1 := mul_nonneg (show 0≤a by linarith) (show 0≤1/2-alpha by linarith)
  have h2 : y≤2-a/2 := by nlinarith only [hs,h1]
  have h3 : y≤3/2 := by linarith
  have h4 := mul_nonneg hy (show 0≤3/2-y by linarith)
  have hz : y=0 := by nlinarith only [hf,h2,h4,hy]
  have ha4 : a=4 := by nlinarith only [hf,hz]
  rw [hz,ha4] at hs
  rw [hz] at ht
  linarith

theorem submacro_minus_one_y (a alpha y : ℝ)
    (ha : 1≤a) (hal : alpha≤1/2) (hy : 0≤y)
    (hs : y=2+a*alpha) (hf : y^2/2=2+3*a/2) : 3≤y := by
  have h1 := mul_nonneg (show 0≤a by linarith) (show 0≤1/2-alpha by linarith)
  have h2 : y≤2+a/2 := by nlinarith only [hs,h1]
  have h3 := mul_nonneg (show 0≤2+a/2-y by linarith) (show 0≤2+a/2+y by linarith)
  have h4 : 0≤a*(a-4) := by nlinarith only [h3,hf]
  have ha4 : 4≤a := by
    by_contra! hh
    have hh' := mul_neg_of_pos_of_neg (show 0<a by linarith) (show a-4<0 by linarith)
    linarith
  by_contra! hh
  have hh' := mul_nonneg (show 0≤3-y by linarith) (show 0≤3+y by linarith)
  nlinarith only [hh',hf,ha4]

theorem submacro_large_negative_offset (a B alpha y : ℝ)
    (ha : 1≤a) (hB : B≤ -2) (hal : 0≤alpha)
    (hs : y=2-a*(1+B-alpha)) : 3≤y := by
  have h := mul_nonneg (show 0≤a by linarith) (show 0≤ -2-B+alpha by linarith)
  nlinarith only [hs,h,ha]

theorem submacro_large_y_fifth (alpha y : ℝ)
    (ha : 0≤alpha) (hal : alpha≤1/2) (hy : 3≤y)
    (hf : 0≤3*alpha^2-5*alpha+5/4+3*y-5*y^2/4) : False := by
  have h1 := mul_nonneg ha (show 0≤1/2-alpha by linarith)
  have h2 := mul_nonneg (show 0≤y-3 by linarith) (show 0≤5*y+3 by linarith)
  nlinarith only [hf,h1,h2,ha]

end Erdos552
#print axioms Erdos552.submacro_pair_third
#print axioms Erdos552.submacro_pair_fourth
#print axioms Erdos552.submacro_pair_fifth
#print axioms Erdos552.submacro_principal_coefficient
#print axioms Erdos552.submacro_positive_offset
#print axioms Erdos552.submacro_zero_offset
#print axioms Erdos552.submacro_minus_one_y
#print axioms Erdos552.submacro_large_negative_offset
#print axioms Erdos552.submacro_large_y_fifth
