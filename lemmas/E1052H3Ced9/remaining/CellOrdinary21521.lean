import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21521
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[710]? = some 21521 ∧
    ordinaryCells[710]? = some 0x87d6bf57adc07d6ed13ad6bafabbeb76f7f6d01f6badbf5d5b6ed1d6d1b7b7bd77783b7b475dfdedf6fbdf568c6fb6edaeadd28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21521 0x87d6bf57adc07d6ed13ad6bafabbeb76f7f6d01f6badbf5d5b6ed1d6d1b7b7bd77783b7b475dfdedf6fbdf568c6fb6edaeadd28 = true := by decide +kernel

theorem closed : (searchMode 21521 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21521
