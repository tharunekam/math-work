import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6709
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[133]? = some 6709 ∧
    ordinaryCells[133]? = some 0x75d5f5bbd6ea3b5c076f41ff575f5f576b6eebbddefa83feffabb5bb6bbbebeafaeb5ffff7fffd51efabb5f57db41d5bada3eaffaf5776fbedebbbddef7d5a0ed7db6b5f7df6bdafbeed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6709 0x75d5f5bbd6ea3b5c076f41ff575f5f576b6eebbddefa83feffabb5bb6bbbebeafaeb5ffff7fffd51efabb5f57db41d5bada3eaffaf5776fbedebbbddef7d5a0ed7db6b5f7df6bdafbeed2f = true := by decide +kernel

theorem closed : (searchMode 6709 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6709
