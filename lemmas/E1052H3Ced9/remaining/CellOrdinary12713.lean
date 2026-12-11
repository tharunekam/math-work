import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12713
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[361]? = some 12713 ∧
    ordinaryCells[361]? = some 0x1dae0ed75deba03bea0ef5beefabb5b6ebaeb5ffbab6ffabebdf5a0003b75d768fbea3eb5dbbd68ed76ddd76d777f563eaeaeddb1d6eb6fabebdf5adbb7d75d76a3ada37fffd7abbb7df7d7af6ef77bdf568ed7db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12713 0x1dae0ed75deba03bea0ef5beefabb5b6ebaeb5ffbab6ffabebdf5a0003b75d768fbea3eb5dbbd68ed76ddd76d777f563eaeaeddb1d6eb6fabebdf5adbb7d75d76a3ada37fffd7abbb7df7d7af6ef77bdf568ed7db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 12713 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12713
