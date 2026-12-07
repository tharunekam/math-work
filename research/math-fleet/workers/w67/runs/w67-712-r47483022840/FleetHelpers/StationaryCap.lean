import Mathlib

namespace FleetHelpers.StationaryCap

theorem tangent (v h : ℝ) : 8*h*v-4*h^2 ≤ 4*v^2 := by
  nlinarith only [sq_nonneg (v-h)]

theorem overflow_range {r u x v : ℝ} (h : v ≤ u) :
    r*x-r^2/8+2*(max (v-x+r/4) 0)^2 ≤ r*u+2*(x-u)^2 := by
  by_cases hv : 0 ≤ v-x+r/4
  · rw [max_eq_left hv]
    have hg : 0 ≤ u+v-2*x+r/2 := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) hg]
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hv))]
    nlinarith only [sq_nonneg (u-x+r/4)]

theorem outgoing_cap_residual {k v : ℝ} (hk : 1 ≤ k) (hv : 0 ≤ v)
    (hkv : v ≤ k) : v ≤ k*(1-max (1-v) 0) := by
  by_cases h : v ≤ 1
  · rw [max_eq_left (by linarith)]
    nlinarith only [mul_nonneg (show 0 ≤ k-1 by linarith) hv]
  · rw [max_eq_right (by linarith)]
    simpa using hkv

theorem overflow_cap_residual {k v : ℝ} (hk : 1 ≤ k) (hv : 0 ≤ v)
    (hkv : v ≤ k) : max (v-1) 0 ≤ (k-1)*(1-max (1-v) 0) := by
  by_cases h : v ≤ 1
  · rw [max_eq_right (by linarith : v-1 ≤ 0),max_eq_left (by linarith : 0 ≤ 1-v)]
    nlinarith only [mul_nonneg (show 0 ≤ k-1 by linarith) hv]
  · rw [max_eq_left (by linarith : 0 ≤ v-1),max_eq_right (by linarith : 1-v ≤ 0)]
    simpa using (show v-1 ≤ k-1 by linarith)

theorem part_share {x y m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (he : 8*m=4*x-2*y-3*d) : x+y ≤ 3*x := by linarith

theorem upper_side_capacity {a b k z : ℝ} (_hk : 0 < k) (ha : k ≤ a)
    (hab : a ≤ b) (hm : a*b ≤ k*(a+b-z)) :
    k*z ≤ k^2-(a-k)^2 := by
  nlinarith only [hm,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hab)]

theorem lower_overflow_capacity {a b k z y u v : ℝ} (ha : k ≤ a)
    (hab : a ≤ b) (h : u=a*b-a-b+z-v) (hv : v ≤ (k-1)*(b-y)) :
    a*(a-k-1)+z+(k-1)*y ≤ u := by
  nlinarith only [h,hv,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hab)]

end FleetHelpers.StationaryCap
