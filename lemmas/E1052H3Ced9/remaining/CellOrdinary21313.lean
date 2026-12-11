import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21313
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[700]? = some 21313 ∧
    ordinaryCells[700]? = some 0xfffbffbffed6fffb5b5bba03ae800fbeaed6c71d401d5d1d5ba3bed5d76b75f6affb56377fabb683ada0dbdbafb5bafb5bc779ed7fd41eedb7777afed7b7bef5ddefb5f6bdb7def7beff5680dd6b6efb6fab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21313 0xfffbffbffed6fffb5b5bba03ae800fbeaed6c71d401d5d1d5ba3bed5d76b75f6affb56377fabb683ada0dbdbafb5bafb5bc779ed7fd41eedb7777afed7b7bef5ddefb5f6bdb7def7beff5680dd6b6efb6fab5b2d = true := by decide +kernel

theorem closed : (searchMode 21313 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21313
