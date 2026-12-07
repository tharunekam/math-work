import Mathlib

namespace FleetHelpers.VarianceDual

theorem row_half {r s j i : ℝ} (h : i+s^2/2-s*r ≤ j) :
    i+(s-r)^2/2 ≤ r^2/2+j := by nlinarith only [h]

theorem scalar_deficit {h q v : ℝ} (hh : 0 < h) (hq : 0 ≤ q) :
    q-q^2/(4*h) ≤ h*(max (1-v) 0)^2+q*v := by
  by_cases hv : v ≤ 1
  · rw [max_eq_left (by linarith)]
    have hx : q-h*(1-v)^2-q*v ≤ q^2/(4*h) := by
      apply (le_div_iff₀ (show 0 < 4*h by positivity)).2
      nlinarith only [sq_nonneg (2*h*(1-v)-q)]
    linarith
  · rw [max_eq_right (by linarith)]
    have hq2 : 0 ≤ q^2/(4*h) := by positivity
    nlinarith only [hq2, mul_nonneg hq (show 0 ≤ v-1 by linarith)]

theorem source_loss {a c p m : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hm : 0 ≤ m) :
    a*min m (p/2)-c*p*m ≤ p/2*max (a-c*p) 0 := by
  by_cases h : m ≤ p/2
  · rw [min_eq_left h]
    have hb := mul_le_mul_of_nonneg_right (le_max_left (a-c*p) 0) hm
    have hd := mul_le_mul_of_nonneg_left h (le_max_right (a-c*p) 0)
    nlinarith only [hb,hd]
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    have hb := mul_le_mul_of_nonneg_right (le_max_left (a-c*p) 0)
      (show 0 ≤ p/2 by positivity)
    have hd := mul_nonneg (mul_nonneg hc hp) (show 0 ≤ m-p/2 by linarith)
    nlinarith only [hb,hd]

theorem source_loss_cap {a c p : ℝ} (hc : 0 < c) :
    p/2*max (a-c*p) 0 ≤ a^2/(8*c) := by
  by_cases h : 0 ≤ a-c*p
  · rw [max_eq_left h]
    apply (le_div_iff₀ (show 0 < 8*c by positivity)).2
    nlinarith only [sq_nonneg (a-2*c*p)]
  · rw [max_eq_right (le_of_lt (lt_of_not_ge h))]
    have hz : 0 ≤ a^2/(8*c) := by positivity
    simpa only [mul_zero] using hz

noncomputable def lower (a b p n m : ℝ) : ℝ :=
  (a+b)/2-a^2/(6*(6-b))-b^2/(6*(6-a))-
    n*a^2/(8*(p-b))-m*b^2/(8*(p-a))

theorem no_light_sources : lower (40/37) (40/37) 8 0 0 = 10120/10101 := by
  norm_num [lower]

theorem two_light_sources : lower (8/7) (8/7) 8 2 0 = 359/357 := by
  norm_num [lower]

theorem six_light_sources : lower (4/3) (4/3) 8 6 0 = 317/315 := by
  norm_num [lower]

theorem eight_light_sources : lower (8/5) (8/5) 8 8 0 = 166/165 := by
  norm_num [lower]

theorem eight_smaller_sources :
    lower (47/30) (47/30) 8 8 0 = 2311601/2310210 := by norm_num [lower]

theorem three_seven_sources : lower (5/2) 1 8 3 7 = 7393/7392 := by
  norm_num [lower]

end FleetHelpers.VarianceDual
