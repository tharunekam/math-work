import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23417
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[786]? = some 23417 ∧
    ordinaryCells[786]? = some 0xed701f7d5dad8c6ebd75eb5ff6adb75db5bdda3ada31da3a38eebbfd5afb6ec76bb580ed6ef7befbebfb77bb6f7bead1db6bedbab5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23417 0xed701f7d5dad8c6ebd75eb5ff6adb75db5bdda3ada31da3a38eebbfd5afb6ec76bb580ed6ef7befbebfb77bb6f7bead1db6bedbab5b29 = true := by decide +kernel

theorem closed : (searchMode 23417 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23417
