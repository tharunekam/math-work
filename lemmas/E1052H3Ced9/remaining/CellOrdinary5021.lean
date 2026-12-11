import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5021
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[76]? = some 5021 ∧
    ordinaryCells[76]? = some 0x3c01f7d5dac7a8f5e8f5aebad7fda8dd7afabb41f47fe8eb7775bbb5ff6adea3b5bdbdebbbddef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5021 0x3c01f7d5dac7a8f5e8f5aebad7fda8dd7afabb41f47fe8eb7775bbb5ff6adea3b5bdbdebbbddef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 5021 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5021
