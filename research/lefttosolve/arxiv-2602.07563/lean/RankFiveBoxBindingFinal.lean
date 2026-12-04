import RankFiveBoxTableCore
import RankFiveBoxInterpolationProof

noncomputable section
namespace WastlundRankFiveBoxBinding

open WastlundRankFiveBoxRecurrence

set_option maxRecDepth 65536 in
theorem elimination (m n z : ℂ) :
    forwardNumerator m n z = horizon n * explicit m n z := by
  exact sub_eq_zero.mp (WastlundRankFiveBoxInterpolation.real_identity m n z)

theorem forward_table (x y u : ℂ) :
    5^10 * forwardNumerator (x+5) (y+5) ((x+5)*(y+5)*u/5) =
      horizon (y+5) * ((x+5)*(y+5))^5 * normalizedTable x y u := by
  rw [elimination, shifted]
  linear_combination horizon (y+5) * normalized_eq (x+5) (y+5) u

end WastlundRankFiveBoxBinding
