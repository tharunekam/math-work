import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20681
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[675]? = some 20681 ∧
    ordinaryCells[675]? = some 0x13afab68f8fbf501bad775b7004da3adba0ebbed6d1368fadbaf7dfeb7d6fbd7f6a003aedf7df575dbdf56ef47ad7a0ebadd7d7fdff7fdab6dda3ada36f6f7aeef077b6bd7f7fb6fb7defab46fb5afb6edaeadd2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20681 0x13afab68f8fbf501bad775b7004da3adba0ebbed6d1368fadbaf7dfeb7d6fbd7f6a003aedf7df575dbdf56ef47ad7a0ebadd7d7fdff7fdab6dda3ada36f6f7aeef077b6bd7f7fb6fb7defab46fb5afb6edaeadd2e = true := by decide +kernel

theorem closed : (searchMode 20681 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20681
