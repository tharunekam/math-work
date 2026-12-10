import Mathlib

/-!
Scalar interfaces for COVER-SENSITIVE-EMPTY-CAPS.md.
The diameter completion, cap disjointness, area integration and lattice averaging
are separate geometric obligations. No new native verification is asserted here.
-/
namespace W57.CoverCaps

/-- Squared distance to a point on a horizontal chord, with the sagitta term. -/
theorem horizontal_chord_sq_bound (D L s x y : ℝ)
    (hL : 0 < L) (hs : -L/2 ≤ s) (hs' : s ≤ L/2)
    (ha : (x+L/2)^2+y^2 ≤ D^2)
    (hb : (x-L/2)^2+y^2 ≤ D^2) :
    (s-x)^2+y^2 ≤ D^2-(L^2/4-s^2) := by
  by_cases hx : 0 ≤ x
  · have hm := mul_nonneg hx (show 0 ≤ s+L/2 by linarith)
    nlinarith only [ha, hm]
  · have hm := mul_nonneg (show 0 ≤ -x by linarith)
        (show 0 ≤ L/2-s by linarith)
    nlinarith only [hb, hm]

/-- The strict parabolic cap margin, avoiding square roots and division. -/
theorem strict_cap_margin (D r w t : ℝ) (hD : 0 < D)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (h : r^2 ≤ D^2-w)
    (hcap : 2*D*t < w) : r+t < D := by
  have htD : t < D := by
    by_contra! hc
    have hm := mul_nonneg hD.le (sub_nonneg.mpr hc)
    nlinarith only [hm,h,hcap,sq_nonneg r,sq_nonneg D]
  by_contra! hc
  have hm := mul_nonneg (show 0 ≤ r-(D-t) by linarith)
      (show 0 ≤ r+(D-t) by linarith)
  nlinarith only [hm,h,hcap,sq_nonneg t]

/-- Algebraic evaluation of the area integral once the half-width is known. -/
theorem cap_integral_identity (D L b : ℝ) (hD : D ≠ 0)
    (hb : b^2 = L^2/4-2*D) :
    ((L^2/4-2*D)*(2*b)-2*b^3/3)/(2*D) = (2*b)^3/(12*D) := by
  rw [← hb]
  field_simp <;> ring

/-- Summed cap-area identity and the lattice-cell bound imply the cover budget. -/
theorem cover_budget (D A C S : ℝ) (hD : 0 < D)
    (harea : A ≤ Real.sqrt 3 / 2 * (C-1)) (hS : S = 12*D*A) :
    S ≤ 6*Real.sqrt 3*D*(C-1) := by
  calc
    S = 12*D*A := hS
    _ ≤ 12*D*(Real.sqrt 3 / 2 * (C-1)) :=
      mul_le_mul_of_nonneg_left harea (by positivity)
    _ = _ := by ring

/-- For long edges the squared-length excess is at least half the square. -/
theorem long_edge_excess (D L : ℝ) (h : 16*D ≤ L^2) :
    L^2/2 ≤ L^2-8*D := by linarith

end W57.CoverCaps
