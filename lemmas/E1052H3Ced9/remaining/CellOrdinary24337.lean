import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24337
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[828]? = some 24337 ∧
    ordinaryCells[828]? = some 0x78ef5707ea37bdeafadebfb407daeb6fd756dbb475b46dedef5ddefbdf57501bedb5f56ed29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24337 0x78ef5707ea37bdeafadebfb407daeb6fd756dbb475b46dedef5ddefbdf57501bedb5f56ed29 = true := by decide +kernel

theorem closed : (searchMode 24337 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24337
