import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18637
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[596]? = some 18637 ∧
    ordinaryCells[596]? = some 0x3c0001b1ed1f6badd40637af5aead75bb4013c7fbfeaebdb5d46dedef5ddefbdf57501bedb5f56ed30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18637 0x3c0001b1ed1f6badd40637af5aead75bb4013c7fbfeaebdb5d46dedef5ddefbdf57501bedb5f56ed30 = true := by decide +kernel

theorem closed : (searchMode 18637 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18637
