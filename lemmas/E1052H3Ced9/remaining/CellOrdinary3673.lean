import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3673
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[33]? = some 3673 ∧
    ordinaryCells[33]? = some 0xf1f407daeb6f57aeadb768eb68dbdbdebbbdf7bead1c6fb6d6beaed29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3673 0xf1f407daeb6f57aeadb768eb68dbdbdebbbdf7bead1c6fb6d6beaed29 = true := by decide +kernel

theorem closed : (searchMode 3673 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3673
