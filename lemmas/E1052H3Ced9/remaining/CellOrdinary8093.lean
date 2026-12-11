import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8093
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[183]? = some 8093 ∧
    ordinaryCells[183]? = some 0xf1f407daeb6fd756dbb475b46dedef5ddefbdf568ec6fb6d6beaed2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8093 0xf1f407daeb6fd756dbb475b46dedef5ddefbdf568ec6fb6d6beaed2a = true := by decide +kernel

theorem closed : (searchMode 8093 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8093
