import Mathlib

namespace W57.WeightedCap

theorem cap_tangent (t z delta : ℝ)
    (hd : delta^2 = 3/4)
    (hcap : (t-1/2)^2+(z+delta)^2 < 1) :
    2*delta*z < t ∧ 2*delta*z < 1-t := by
  constructor
  · nlinarith [sq_nonneg t, sq_nonneg z]
  · nlinarith [sq_nonneg (1-t), sq_nonneg z]

theorem cap_near_endpoint (t z : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hz : 0 ≤ z) (hz' : z < 1/6) :
    t^2+z^2 < (2/3)^2 := by
  have ht2 := mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1/2+t by linarith)
  have hz2 := mul_nonneg (show 0 ≤ 1/6-z by linarith) (show 0 ≤ 1/6+z by linarith)
  nlinarith

theorem cap_far_other (delta z d : ℝ)
    (hd : 5/6 < delta) (hz : z < 1-delta)
    (h : delta ≤ d+z) : 2/3 < d := by
  linarith

theorem cap_weight_positive (delta sigma pi w : ℝ)
    (hd : 6/7 < delta) (hp : pi < 22/7)
    (hs : sigma = pi/6-delta/2)
    (hw : w ≤ 8*sigma) : 0 < delta-w := by
  linarith

theorem weighted_cover_budget (area eligible delta sites cover cost saved : ℝ)
    (harea : eligible = area-cost+saved)
    (hcap : eligible ≤ delta*(sites+cover-1)) :
    area ≤ delta*(sites-1)+cost+(delta*cover-saved) := by
  linarith

theorem capacity_no_gain (q N : ℕ) (epsilon : ℝ)
    (he : epsilon < 1) (hq : (q:ℝ) ≤ (N:ℝ)+epsilon) :
    q ≤ N := by
  by_contra! hn
  have hnat : N+1 ≤ q := Nat.succ_le_of_lt hn
  have hreal : (N:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast hnat
  linarith

end W57.WeightedCap
