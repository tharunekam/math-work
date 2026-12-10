import Mathlib

namespace Fleet661

/-- The target-line direction has norm q, for q=1+T^2. -/
theorem movingMask_target_direction_norm (T : ℤ) :
    ((1+T^2)-2)^2+(2*T)^2=(1+T^2)^2 := by
  ring

/-- The two highest vector terms encode the relative angle and scalar slope difference. -/
theorem movingMask_angle_dot (a b c d u v : ℤ) :
    (d-b)*(a*u-c*v)+(a-c)*(b*u-d*v)=(b*c-a*d)*(v-u) := by
  ring

/-- A nonconstant quadratic with nonzero leading term has at most two roots at a level. -/
theorem movingMask_line_two (A B C y z w : ℤ) (ha : A ≠ 0)
    (hyz : y ≠ z) (hyw : y ≠ w)
    (h1 : A*y^2+B*y+C=A*z^2+B*z+C)
    (h2 : A*y^2+B*y+C=A*w^2+B*w+C) : z=w := by
  have h3 : (y-z)*(A*(y+z)+B)=0 := by linear_combination h1
  have h4 : (y-w)*(A*(y+w)+B)=0 := by linear_combination h2
  have h5 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hyz)
  have h6 := (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hyw)
  have h7 : A*(z-w)=0 := by linear_combination h5-h6
  exact sub_eq_zero.mp ((mul_eq_zero.mp h7).resolve_left ha)

/-- Perturbation of a squared norm, given a bound on its dot term and residual norm. -/
theorem movingMask_perturbation (a b x y E F : ℝ)
    (hd : |a*x+b*y| ≤ E) (hn : x^2+y^2 ≤ F) :
    |(a+x)^2+(b+y)^2-(a^2+b^2)| ≤ 2*E+F := by
  have h := abs_le.mp hd
  apply abs_le.mpr
  constructor
  · nlinarith only [h.1, hn, sq_nonneg x, sq_nonneg y]
  · nlinarith only [h.2, hn]

/-- An explicit uniform small-residual condition for separation of angular bins. -/
theorem movingMask_error_small (Q v : ℝ)
    (hQ : 1 ≤ Q) (hv : 0 ≤ v) (h : 10*Q*v < 1) :
    8*Q*v+4*Q*v^2 < 1 := by
  have hp : 0 ≤ (Q-1)*v := mul_nonneg (sub_nonneg.mpr hQ) hv
  have hs : v < 1/10 := by nlinarith only [h,hp]
  have hQ0 : 0 ≤ Q := by linarith only [hQ]
  have hp0 : 0 ≤ Q*v := mul_nonneg hQ0 hv
  have hm : 0 ≤ (Q*v)*(1-4*v) := mul_nonneg hp0 (by linarith only [hs])
  nlinarith only [h,hm,hp0]

/-- Disjoint normalized angular bins contain no common attained label. -/
theorem movingMask_bin_separation (L L' R S E : ℝ)
    (h1 : |L-2*R| ≤ E) (h2 : |L'-2*S| ≤ E)
    (h : R+E < S) : L ≠ L' := by
  have h3 := (abs_le.mp h1).2
  have h4 := (abs_le.mp h2).1
  intro he
  linarith only [h3,h4,h,he]

end Fleet661
