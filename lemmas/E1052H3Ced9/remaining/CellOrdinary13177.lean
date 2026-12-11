import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13177
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[380]? = some 13177 ∧
    ordinaryCells[380]? = some 0x3c0077fb51f57daebafb6bd5fa3ebfbfebab75bb47fd7fdbfa000d8ebd1d7fd40751ed7013dff5ff5ff6f75ff57b51b7b7bd777bef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13177 0x3c0077fb51f57daebafb6bd5fa3ebfbfebab75bb47fd7fdbfa000d8ebd1d7fd40751ed7013dff5ff5ff6f75ff57b51b7b7bd777bef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 13177 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13177
