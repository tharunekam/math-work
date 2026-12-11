import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19777
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[637]? = some 19777 ∧
    ordinaryCells[637]? = some 0xf004dadd5ded5f6bafb6bb5aef41bb513dff5d5d6bb5f57683adff7568fab7b7bd777bef7d5a37db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19777 0xf004dadd5ded5f6bafb6bb5aef41bb513dff5d5d6bb5f57683adff7568fab7b7bd777bef7d5a37db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 19777 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19777
