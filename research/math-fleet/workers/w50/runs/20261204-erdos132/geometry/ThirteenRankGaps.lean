import Mathlib

namespace Erdos132.ThirteenRankGaps

/-- Positive homogeneous coordinates for the two restrictions on the end gaps.
    A and B are the first and last squared-distance gaps, H is the sum in between. -/
theorem positive_chart {A B H : ℝ} (a0 : 0 < A) (b0 : 0 < B) (h0 : 0 < H)
    (perimeter : 16*A < H+B) (second : B < A+H) :
    ∃ a b c d : ℝ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
      let Z := 15*a*c + 16*a*d + 16*b*c + 16*b*d
      Z*A = H*(2*a*c+a*d) ∧ Z*B = H*(17*a*c+16*b*c) := by
  refine ⟨16*A, H+B-16*A, B, A+H-B, by positivity, by linarith,
    b0, by linarith, ?_⟩
  dsimp only
  constructor <;> ring

/-- Increasing a spoke length and decreasing its cosine increases the square
    distance to a diameter mate of the old point. -/
theorem larger_angle_and_radius {r s t x y : ℝ} (hr : 0<r) (ht : 0<t)
    (hs : r≤s) (angle : y<x) (mate : 2*t*x≤r) :
    r^2+t^2-2*r*t*x < s^2+t^2-2*s*t*y := by
  have lower : 2*t*y < 2*t*x := mul_lt_mul_of_pos_left angle (by positivity)
  have h₁ := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s+r-2*t*y by linarith)
  have h₂ := mul_pos (mul_pos (show 0<2*r by positivity) ht) (sub_pos.mpr angle)
  nlinarith only [h₁,h₂]

#print axioms positive_chart
#print axioms larger_angle_and_radius
end Erdos132.ThirteenRankGaps
