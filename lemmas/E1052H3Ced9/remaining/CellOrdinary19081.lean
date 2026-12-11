import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19081
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[609]? = some 19081 ∧
    ordinaryCells[609]? = some 0x76b800ef7d5f6d6df75f56ebb57fdab6dd7beb475b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19081 0x76b800ef7d5f6d6df75f56ebb57fdab6dd7beb475b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 19081 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19081
