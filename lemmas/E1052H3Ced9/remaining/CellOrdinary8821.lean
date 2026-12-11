import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8821
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[210]? = some 8821 ∧
    ordinaryCells[210]? = some 0x1e003dabadecf7ddf7dfdea3bb7edf7abfed58867afbfffdffff558e3abd6f6f7fb7fdffb56dff57683b5b5d68dbdbdebbbddef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8821 0x1e003dabadecf7ddf7dfdea3bb7edf7abfed58867afbfffdffff558e3abd6f6f7fb7fdffb56dff57683b5b5d68dbdbdebbbddef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 8821 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8821
