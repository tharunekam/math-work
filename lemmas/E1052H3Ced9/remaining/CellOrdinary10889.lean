import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10889
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[285]? = some 10889 ∧
    ordinaryCells[285]? = some 0x1dae00003bdf51f7d5dadf5a03efabbeb5809baf463a3ed75aebaeb5d5d68ed7fd5debdf5a03fedd75da37f7fd5b41f57ffd7abbb7df7d7aeef77bdf568ed7db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10889 0x1dae00003bdf51f7d5dadf5a03efabbeb5809baf463a3ed75aebaeb5d5d68ed7fd5debdf5a03fedd75da37f7fd5b41f57ffd7abbb7df7d7aeef77bdf568ed7db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 10889 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10889
