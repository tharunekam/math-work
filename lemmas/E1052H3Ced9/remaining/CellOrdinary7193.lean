import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7193
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[150]? = some 7193 ∧
    ordinaryCells[150]? = some 0x78fa03ed75b7d75aeadb768eb68dbdbdebbbdf7bead1c6fb6d6beaed28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7193 0x78fa03ed75b7d75aeadb768eb68dbdbdebbbdf7bead1c6fb6d6beaed28 = true := by decide +kernel

theorem closed : (searchMode 7193 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7193
