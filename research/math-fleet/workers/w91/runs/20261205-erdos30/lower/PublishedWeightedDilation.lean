import WeightedDilation
import RokickiDogon2046

namespace W91.WeightedDilation

open W91.ExactDoublingObstruction

/-- The published 2,046-mark ruler fits at side 2,030. Its sixteen surplus
marks force a loss of at least 16(b−1) along every integer dilation. -/
theorem published_sixteen (b a : ℕ) (hb : 2 ≤ b) (hm : 2030 ≤ b^a) :
    ∃ j < a+2, squareSize (b^(j+1)*2030)+(b-1)*16 ≤ b*squareSize (b^j*2030) :=
  loss_from_surplus b 2030 16 a hb (by decide) hm W91.RokickiDogon2046.square_surplus

/-- Eleven comparisons suffice on the binary ray of the published ruler. -/
theorem published_binary_eleven :
    ∃ j < 11, squareSize (2^(j+1)*2030)+16 ≤ 2*squareSize (2^j*2030) := by
  exact loss_of_horizon 2 2030 16 11 2039 (by decide)
    W91.RokickiDogon2046.square_surplus (by decide) (by decide)

theorem published_ternary_thirty_two :
    ∃ j < 9, squareSize (3^(j+1)*2030)+32 ≤ 3*squareSize (3^j*2030) := by
  exact loss_of_horizon 3 2030 16 9 6322 (by decide)
    W91.RokickiDogon2046.square_surplus (by decide) (by decide)

theorem published_three_comparisons (b : ℕ) (hb : 2030 ≤ b) :
    ∃ j < 3, squareSize (b^(j+1)*2030)+(b-1)*16 ≤ b*squareSize (b^j*2030) := by
  simpa only [pow_one] using published_sixteen b 1 (by omega) (by simpa only [pow_one] using hb)

end W91.WeightedDilation
