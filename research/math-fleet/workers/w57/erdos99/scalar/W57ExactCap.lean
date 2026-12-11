import Mathlib

namespace W57.ExactCap

theorem outside_projection (s t h z : ℝ)
    (hs : s ≤ 0) (ht : 0 ≤ t) (hh : 0 ≤ h) (hz : 0 ≤ z)
    (ha : 1 ≤ s^2+h^2) :
    1 ≤ (s-t)^2+(h+z)^2 := by
  have hst := mul_nonpos_of_nonpos_of_nonneg hs ht
  have hhz := mul_nonneg hh hz
  nlinarith [sq_nonneg t, sq_nonneg z]

theorem cap_left (s t h z delta : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (ht : 0 ≤ t)
    (hh : 0 ≤ h) (hz : 0 ≤ z) (hd : 0 < delta)
    (hd2 : delta^2 = 3/4) (ha : 1 ≤ s^2+h^2) :
    (t-1/2)^2+(z+delta)^2 ≤ (s-t)^2+(h+z)^2 := by
  have hs2 : s^2 ≤ 1/4 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hs')
      (show 0 ≤ 1/2+s by linarith)
    nlinarith
  have hh2 : delta ≤ h := by
    by_contra! hn
    have hprod := mul_pos (sub_pos.mpr hn) (show 0 < delta+h by linarith)
    nlinarith
  have h1 := mul_nonneg (sub_nonneg.mpr hs') ht
  have h2 := mul_nonneg (sub_nonneg.mpr hh2) hz
  nlinarith

theorem cap_right (s t h z delta : ℝ)
    (hs : 1/2 ≤ s) (hs' : s ≤ 1) (ht : t ≤ 1)
    (hh : 0 ≤ h) (hz : 0 ≤ z) (hd : 0 < delta)
    (hd2 : delta^2 = 3/4) (ha : 1 ≤ (1-s)^2+h^2) :
    (t-1/2)^2+(z+delta)^2 ≤ (s-t)^2+(h+z)^2 := by
  have H := cap_left (1-s) (1-t) h z delta
    (by linarith) (by linarith) (by linarith) hh hz hd hd2 ha
  nlinarith only [H]

theorem cap_rectangle_budget (area delta sigma m k tau pi : ℝ)
    (hs : delta+2*sigma = pi/3)
    (h : area < delta*((m+1)*(k+1)+tau-1)+sigma*(2*(m+k))) :
    area-delta*m*k < (pi/3)*(m+k)+delta*tau := by
  calc
    area-delta*m*k < delta*((m+1)*(k+1)+tau-1)+sigma*(2*(m+k))-delta*m*k :=
      sub_lt_sub_right h _
    _ = (delta+2*sigma)*(m+k)+delta*tau := by ring
    _ = _ := by rw [hs]

end W57.ExactCap
