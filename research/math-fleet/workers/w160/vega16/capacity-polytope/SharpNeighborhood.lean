import Mathlib

namespace W160SharpNeighborhood

/-- Last interpolation step for every direction from a balanced pentagon.
The hypotheses are the mean mixed cost and the second-order target cost. -/
theorem interpolate_all_directions (t β cross target : ℝ)
    (ht : 0 ≤ t) (hu : t ≤ 3/1283) (hβ : 0 ≤ β)
    (hc : cross ≤ 2/25 - 3*β/4000)
    (he : target ≤ 2/25 + 2*(2/5-2/25)*β) :
    (1-t)^2*(2/25) + 2*t*(1-t)*cross + t^2*target ≤ 2/25 := by
  have h1 : 0 ≤ 1-t := by linarith
  have h2 : 0 ≤ 2*t*(1-t) := mul_nonneg (mul_nonneg (by norm_num) ht) h1
  have h3 := mul_le_mul_of_nonneg_left hc h2
  have h4 := mul_le_mul_of_nonneg_left he (sq_nonneg t)
  calc
    _ ≤ (1-t)^2*(2/25) + 2*t*(1-t)*(2/25-3*β/4000) +
        t^2*(2/25+2*(2/5-2/25)*β) := by linarith
    _ = 2/25 + (β*t)*(1283*t-3)/2000 := by ring
    _ ≤ 2/25 := by
      have h5 : 1283*t-3 ≤ 0 := by linarith
      have h6 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ ht) h5
      linarith

end W160SharpNeighborhood
