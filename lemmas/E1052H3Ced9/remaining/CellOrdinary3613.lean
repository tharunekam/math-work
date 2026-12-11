import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3613
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[31]? = some 3613 ∧
    ordinaryCells[31]? = some 0xdc007daeb60fd756ebd7d5d7b683ada3b47befb5babb76fb5befd777bb7bdf568ed7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3613 0xdc007daeb60fd756ebd7d5d7b683ada3b47befb5babb76fb5befd777bb7bdf568ed7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 3613 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3613
