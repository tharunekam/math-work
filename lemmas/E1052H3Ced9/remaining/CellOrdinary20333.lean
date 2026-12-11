import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20333
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[661]? = some 20333 ∧
    ordinaryCells[661]? = some 0x27756b80ed7aebadddb5bb4075dd75f6fb75debabbb6b771dbaed71d5c1bb6bbfd41d1d5d1f5afab7d7daddddebfb501f7d5dadbaebebeb5ff6adb768eb68dbdbdebbbc0754db47543b6d7b6bd7f7fb6fb7defab463bd5d76afb6edaeadd2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20333 0x27756b80ed7aebadddb5bb4075dd75f6fb75debabbb6b771dbaed71d5c1bb6bbfd41d1d5d1f5afab7d7daddddebfb501f7d5dadbaebebeb5ff6adb768eb68dbdbdebbbc0754db47543b6d7b6bd7f7fb6fb7defab463bd5d76afb6edaeadd2c = true := by decide +kernel

theorem closed : (searchMode 20333 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20333
