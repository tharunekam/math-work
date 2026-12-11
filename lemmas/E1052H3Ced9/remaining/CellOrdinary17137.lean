import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17137
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[532]? = some 17137 ∧
    ordinaryCells[532]? = some 0x7800fbeaed7df5ac7d6d07af7d5aeaebad0075f6a0efabed468eb77affb56dbb475f6b68dbdbdebbbdf7beaea037db6beaeaed34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17137 0x7800fbeaed7df5ac7d6d07af7d5aeaebad0075f6a0efabed468eb77affb56dbb475f6b68dbdbdebbbdf7beaea037db6beaeaed34 = true := by decide +kernel

theorem closed : (searchMode 17137 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17137
