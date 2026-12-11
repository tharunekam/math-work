import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24097
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[817]? = some 24097 ∧
    ordinaryCells[817]? = some 0x3c1d1b80980e8e8ddebfb407daeb6fd756dbb475b46dedef5ddefbdf57501bedb5f56ed28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24097 0x3c1d1b80980e8e8ddebfb407daeb6fd756dbb475b46dedef5ddefbdf57501bedb5f56ed28 = true := by decide +kernel

theorem closed : (searchMode 24097 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24097
