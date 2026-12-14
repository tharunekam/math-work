import Mathlib

namespace W57.MatchingLens

theorem four_distances_identity (x y u v p q : ℝ) :
    ((x + u + p)^2 + (y + v + q)^2 +
     (x + u - p)^2 + (y + v - q)^2 +
     (x - u + p)^2 + (y - v + q)^2 +
     (x - u - p)^2 + (y - v - q)^2) / 4 =
       x^2 + y^2 + u^2 + v^2 + p^2 + q^2 := by
  ring

theorem midpoint_separation (z d e : ℝ)
    (hd0 : 0 ≤ d) (he0 : 0 ≤ e)
    (hd : d ≤ 21 / 20) (he : e ≤ 21 / 20)
    (h : 1 ≤ z + (d^2 + e^2) / 4) : 4 / 9 < z := by
  have hd' : d^2 ≤ (21 / 20 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 21 / 20 + d by linarith)]
  have he' : e^2 ≤ (21 / 20 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 21 / 20 + e by linarith)]
  nlinarith

theorem ear_height (d h : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 21 / 20)
    (hh0 : 0 ≤ h) (hh : h^2 = 1 - d^2 / 4) : 5 / 6 < h := by
  have hd' : d^2 ≤ (21 / 20 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 21 / 20 + d by linarith)]
  by_contra! hle
  have hh' : h^2 ≤ (5 / 6 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 5 / 6 + h by linarith)]
  nlinarith

theorem midpoint_boundary_clearance (t : ℝ) (ht : 1/4 ≤ t)
    (ht' : t ≤ 441/1600) : 1/9 < t * (1-t) := by
  have h : 0 ≤ (t - 1/4) * (3/4 - t) := by
    exact mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem cosine_margin (s : ℝ) (hs : 0 ≤ s) (h : s^2 = 5) :
    73/240 < (s-1)/4 := by
  by_contra! hle
  have hle' : s ≤ 133/60 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hle') (show 0 ≤ 133/60 + s by linarith)]

theorem mixed_disk_credit (k h p : ℝ) :
    (k-h)*(p/144)+h*(p/9) = (p/144)*(k+15*h) := by ring

end W57.MatchingLens
