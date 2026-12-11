import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6569
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[127]? = some 6569 ∧
    ordinaryCells[127]? = some 0x1e000fbfebaebefbeafedafab076bbaeb683ebd6f5a3ebd7d6b6dde8db6f5d5ff7fdff6add7aeeedf576da0eb68ed75776eef5ddeef7bead1d7db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6569 0x1e000fbfebaebefbeafedafab076bbaeb683ebd6f5a3ebd7d6b6dde8db6f5d5ff7fdff6add7aeeedf576da0eb68ed75776eef5ddeef7bead1d7db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 6569 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6569
