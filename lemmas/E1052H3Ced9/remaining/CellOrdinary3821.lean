import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3821
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[36]? = some 3821 ∧
    ordinaryCells[36]? = some 0xf007daeb6ebad7aeadbadf6d1d6d1beaeedf77aeef77bdf568ed7db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3821 0xf007daeb6ebad7aeadbadf6d1d6d1beaeedf77aeef77bdf568ed7db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 3821 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3821
