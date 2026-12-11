import Mathlib

namespace W57.ShallowCollar

theorem interpolation_identity (ax ay bx byy x y t : ℝ) :
    (x - ((1-t)*ax+t*bx))^2 + (y - ((1-t)*ay+t*byy))^2 =
      (1-t)*((x-ax)^2+(y-ay)^2) + t*((x-bx)^2+(y-byy)^2) -
        t*(1-t)*((ax-bx)^2+(ay-byy)^2) := by
  ring

theorem unit_segment_clearance (a b c t : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : c = (1-t)*a + t*b - t*(1-t)) :
    3/4 ≤ c := by
  have h1 := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ha)
  have h2 := mul_nonneg ht (sub_nonneg.mpr hb)
  nlinarith [sq_nonneg (t-1/2)]

theorem unit_segment_clearance_strict (a b c t : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hne : 1 < a ∨ 1 < b)
    (hc : c = (1-t)*a + t*b - t*(1-t)) :
    3/4 < c := by
  by_cases hmid : t = 1/2
  · subst t
    rcases hne with h | h <;> nlinarith
  · have h1 := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ha)
    have h2 := mul_nonneg ht (sub_nonneg.mpr hb)
    have hh : 0 < (t-1/2)^2 := by
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hmid)
    nlinarith

theorem replacement_budget (area eroded delta pop tau coeff perim : ℝ)
    (_hd : 0 < delta)
    (harea : area ≤ eroded + coeff * perim)
    (hcount : eroded ≤ delta * (pop + tau - 1)) :
    area ≤ delta * (pop + tau - 1) + coeff * perim := by
  linarith

theorem rectangle_budget (area delta m k tau coeff : ℝ)
    (h : area < delta * ((m+1)*(k+1) + tau - 1) + coeff * (2*(m+k))) :
    area - delta*m*k < (delta+2*coeff)*(m+k)+delta*tau := by
  calc
    area - delta*m*k < delta * ((m+1)*(k+1) + tau - 1) +
        coeff * (2*(m+k)) - delta*m*k := sub_lt_sub_right h _
    _ = _ := by ring

end W57.ShallowCollar
