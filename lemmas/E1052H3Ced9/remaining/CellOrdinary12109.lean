import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12109
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[333]? = some 12109 ∧
    ordinaryCells[333]? = some 0x37006d1bed1baebefbb5eafd01318ff1feffaeadd7b5ed76d1ff7bee800278ffe83fc04f7fc04f7fdff63fdffb7d5f57a8ddabbb7b7aeef77bdf568ed7db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12109 0x37006d1bed1baebefbb5eafd01318ff1feffaeadd7b5ed76d1ff7bee800278ffe83fc04f7fc04f7fdff63fdffb7d5f57a8ddabbb7b7aeef77bdf568ed7db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 12109 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12109
