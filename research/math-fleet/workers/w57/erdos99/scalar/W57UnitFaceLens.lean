import Mathlib

/-! Scalar interfaces for UNIT-FACE-LENS-REFILL.md.
These do not assert the planar face geometry, integration, or lattice averaging. -/
namespace W57.UnitFaceLens

theorem segment_clearance_sq {t h : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 1 ≤ t^2+h^2) (hb : 1 ≤ (1-t)^2+h^2) :
    (3:ℝ)/4 ≤ h^2 := by
  rcases le_total t (1/2:ℝ) with ht | ht
  · have hp := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1/2+t by linarith)
    nlinarith only [hp,ha]
  · have hp := mul_nonneg (show 0 ≤ t-1/2 by linarith)
      (show 0 ≤ 3/2-t by linarith)
    nlinarith only [hp,hb]

theorem lens_midpoint_sq {x y : ℝ}
    (ha : x^2+y^2 ≤ 1) (hb : (x-1)^2+y^2 ≤ 1) :
    (x-1/2)^2+y^2 ≤ 3/4 := by
  nlinarith only [ha,hb]

theorem radial_angle_exclusion {r s c : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hr1 : r ≤ 1) (hs1 : s ≤ 1)
    (hc : 1/2 < c) :
    r^2+s^2-2*r*s*c < 1 := by
  have hp := mul_pos (mul_pos hr hs) (show 0 < 2*c-1 by linarith)
  rcases le_total r s with h | h
  · have hq := mul_nonneg (le_of_lt hr) (sub_nonneg.mpr h)
    have ht := mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ 1+s by linarith)
    nlinarith only [hp,hq,ht]
  · have hq := mul_nonneg (le_of_lt hs) (sub_nonneg.mpr h)
    have ht := mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ 1+r by linarith)
    nlinarith only [hp,hq,ht]

theorem lens_union_budget {l a u sectors overlap v : ℝ}
    (hs : sectors ≤ Real.pi/2*(l-2))
    (ho : l*(Real.pi/3-Real.sqrt 3/4)-6*(Real.pi/6-Real.sqrt 3/4) ≤ overlap)
    (hu : u ≤ sectors-overlap) (hv : v = a-u) :
    a-(Real.pi/6+Real.sqrt 3/4)*l+3*Real.sqrt 3/2 ≤ v := by
  linarith only [hs,ho,hu,hv]

theorem aggregate_face_credit {rho a L J m tau gain : ℝ}
    (hrho : rho = 2/Real.sqrt 3)
    (hgain : rho*(a-(Real.pi/6+Real.sqrt 3/4)*L+3*Real.sqrt 3/2*J)-m ≤ gain)
    (hcap : gain ≤ tau-1) :
    rho*(a-(Real.pi/6+Real.sqrt 3/4)*L)+3*J-tau+1 ≤ m := by
  have hroot : Real.sqrt (3:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hmul : rho * Real.sqrt 3 = 2 := by rw [hrho]; field_simp
  have hrewrite : rho*(a-(Real.pi/6+Real.sqrt 3/4)*L+3*Real.sqrt 3/2*J) =
      rho*(a-(Real.pi/6+Real.sqrt 3/4)*L)+3*J := by
    calc
      _ = rho*(a-(Real.pi/6+Real.sqrt 3/4)*L) + (rho*Real.sqrt 3)*(3/2*J) := by ring
      _ = _ := by rw [hmul]; ring
  rw [hrewrite] at hgain
  linarith only [hgain,hcap]

end W57.UnitFaceLens
