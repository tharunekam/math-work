import Mathlib

/-! # Quartic remainder and two spatial moment penalties in the modular B3 inequality -/

namespace W34SpatialStability

theorem quartic_remainder {a s v r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) (hr : r^2 ≤ s * v) :
    a*s*v + ((2-a)/(6-a))*v^2 ≤ (s+2*r+v)^2-s^2-4*s*r := by
  have hd : 0 < 6-a := by linarith
  have hp := mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr ha')) (sub_nonneg.mpr hr)
  have he : (6-a)*((s+2*r+v)^2-s^2-4*s*r-a*s*v)-(2-a)*v^2 =
      (6-a)*(2-a)*(s*v-r^2)+((6-a)*r+2*v)^2 := by ring
  have hb : 0 ≤ (6-a)*((s+2*r+v)^2-s^2-4*s*r-a*s*v)-(2-a)*v^2 := by
    rw [he]
    exact add_nonneg hp (sq_nonneg _)
  have hdiv : ((2-a)*v^2)/(6-a) ≤ (s+2*r+v)^2-s^2-4*s*r-a*s*v := by
    apply (div_le_iff₀ hd).mpr
    nlinarith only [hb]
  rw [div_mul_eq_mul_div]
  linarith only [hdiv]

theorem cartesian_remainder (a x y u v : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 2) :
    a*(x^2+y^2)*(u^2+v^2)+((2-a)/(6-a))*(u^2+v^2)^2 ≤
    ((x+u)^2+(y+v)^2)^2-(x^2+y^2)^2-4*(x^2+y^2)*(x*u+y*v) := by
  have hr : (x*u+y*v)^2 ≤ (x^2+y^2)*(u^2+v^2) := by nlinarith [sq_nonneg (x*v-y*u)]
  have h := quartic_remainder ha ha' hr
  convert h using 1 <;> ring

theorem spatial_bessel {E d v : ℝ}
    (h : ∀ j k : ℝ, 0 ≤ E-2*j*d-2*k*v+(2/3)*j^2+(8/45)*k^2) :
    (3/2)*d^2+(45/8)*v^2 ≤ E := by
  nlinarith only [h ((3/2)*d) ((45/8)*v)]

theorem quartic_centroid {E d : ℝ}
    (h : ∀ k : ℝ, 0 ≤ E-2*k*(2*d^2)+(8/45)*k^2) :
    (45/2)*d^4 ≤ E := by
  nlinarith only [h ((45/4)*d^2)]

end W34SpatialStability
