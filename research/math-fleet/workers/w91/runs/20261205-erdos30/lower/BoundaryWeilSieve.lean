import Mathlib.Tactic

namespace W91.BoundaryWeilSieve

/-- Normalize the projective point-count bound while accounting for the
geometric and rational points omitted above the boundary. -/
theorem normalized_error (d H R r b B q : ℝ) (hd : 0 < d)
    (hr : 3 ≤ r) (hR : 2 ≤ R) (hb : 0 ≤ b) (hbr : b ≤ r)
    (hw : |d * B + b - (q + 1)| ≤ (d * H + 2 - r) * R) :
    |B - q / d| ≤ H * R := by
  have hbudget : (2 - r) * R + (r - 1) ≤ 0 := by
    nlinarith [mul_nonneg (show 0 ≤ r - 2 by linarith) (show 0 ≤ R - 2 by linarith)]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hw
  have bound : |d * B - q| ≤ d * (H * R) := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hlo, hhi, hbudget, hb, hbr, hr]
  have eqn : d * (B - q / d) = d * B - q := by
    field_simp [ne_of_gt hd]
  rw [← eqn, abs_mul, abs_of_pos hd] at bound
  by_contra! hlt
  exact (not_lt_of_ge bound) (mul_lt_mul_of_pos_left hlt hd)

/-- A strict margin remains after deleting sixteen exceptional places. -/
theorem positive_after_sixteen (w K A X : ℝ) (hw : 0 < w) (hK : 2 ≤ K)
    (hA : 0 ≤ A) (hscale : w * A = K) (hX : 9 * A + 1 ≤ X) :
    16 < w * X ^ 2 - K * (9 * X) := by
  have hx0 : 0 ≤ X := by linarith
  have hbase : X ≤ X ^ 2 - 9 * A * X := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hX) hx0]
  have hscaled := mul_le_mul_of_nonneg_left hbase hw.le
  have hfirst := mul_le_mul_of_nonneg_left hX hw.le
  have hcancel : w * A * X = K * X := by rw [hscale]
  nlinarith only [hscaled, hfirst, hcancel, hscale, hK, hw]

end W91.BoundaryWeilSieve
