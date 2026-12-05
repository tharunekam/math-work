import WindowBound90
import Certified24
import Certified30

namespace FourTermInterval

/-- Three certified 30-position bounds give 18 + 18 + 18 = 54. -/
theorem upper90_le54_three_blocks {chosen : Nat → Bool} (free : Free chosen 90) :
    count chosen 0 90 ≤ 54 :=
  upper90_of_block30 Certified30.upper30 free

/-- The 24, 24, 24, 18 partition gives the stronger bound 14 + 14 + 14 + 11 = 53. -/
theorem upper90_le53 {chosen : Nat → Bool} (free : Free chosen 90) :
    count chosen 0 90 ≤ 53 :=
  upper90_of_block24 Certified24.upper24 free

/-- Both interval bounds apply to the ordinary natural-number count of selected bits. -/
theorem mask90_window_bounds (x : BitVec 90) (free : Free x.getLsbD 90) :
    count x.getLsbD 0 90 ≤ 53 ∧ count x.getLsbD 0 90 ≤ 54 :=
  ⟨upper90_le53 free, upper90_le54_three_blocks free⟩

#print axioms upper90_le54_three_blocks
#print axioms upper90_le53
#print axioms mask90_window_bounds

end FourTermInterval
