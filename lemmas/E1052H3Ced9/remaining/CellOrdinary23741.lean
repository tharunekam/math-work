import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23741
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[798]? = some 23741 ∧
    ordinaryCells[798]? = some 0x76b803df7daebeadfaffbff6adb75dda3ada31c7103aed6d77fab5dbb76b7adf7f5fdbbddbdefab476d7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23741 0x76b803df7daebeadfaffbff6adb75dda3ada31c7103aed6d77fab5dbb76b7adf7f5fdbbddbdefab476d7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 23741 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23741
