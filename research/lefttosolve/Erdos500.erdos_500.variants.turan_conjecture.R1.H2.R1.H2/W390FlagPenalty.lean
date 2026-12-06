import W390FlagPenaltyRows1
import W390FlagPenaltyRows2
import W390FlagPenaltyRows3
import W390FlagPenaltyRows4
import W390FlagPenaltyRows5
import W390FlagPenaltyRows6
import W390FlagPenaltyRows7
import W390FlagPenaltyRows8

namespace W390FlagPenalty

theorem least_penalty {m : ℕ} (bound : m < 2^20) (nonempty : nonemptyQuads m = true)
    (least : ∀ p : List ℕ, p.Perm (List.range 6) →
      m ≤ W251Six.relabel m (W251Six.inducedBits p)) :
    -(10224 : ℤ) * (threeQuartets m : ℤ) ≤ W251Flags.totalScore m := by
  apply least_penalty_of_rows _ bound nonempty least
  intro q hq
  simp only [highValues, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact high_75
  · exact high_76
  · exact high_77
  · exact high_79
  · exact high_86
  · exact high_87
  · exact high_94
  · exact high_95
  · exact high_116
  · exact high_117
  · exact high_119
  · exact high_127
  · exact high_222
  · exact high_223
  · exact high_235
  · exact high_236
  · exact high_237
  · exact high_239
  · exact high_254
  · exact high_255
  · exact high_507
  · exact high_511
  · exact high_1023

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem sharp_example :
    nonemptyQuads 78117 = true ∧ threeQuartets 78117 = 1 ∧
      W251Flags.totalScore 78117 = -10224 := by
  rw [← fastTotal_eq]
  decide +kernel

end W390FlagPenalty
