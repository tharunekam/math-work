import OMAReductions.R_erdos_132_R2_H2_R1

namespace Erdos132OuterLayerReview

/-- The numerical form of the outer-layer assumption at n=4 and k=2. -/
theorem outer_layer_bound (m : ℕ) (h : 1 ≤ m) :
    4 < (4 * 2 - 3) * m := by omega

/-- The numerical form of the few-distances hypothesis for the rhombus. -/
theorem two_lengths_fit : (2 : ℕ) + 2 ≤ 4 / 2 + 2 := by decide

end Erdos132OuterLayerReview
