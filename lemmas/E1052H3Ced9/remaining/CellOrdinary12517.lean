import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12517
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[350]? = some 12517 ∧
    ordinaryCells[350]? = some 0x1e3e800fb5bbb7d5d63475faea36f5f57683ada3adedef5ddefbdf568ec6fb6d6beaed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12517 0x1e3e800fb5bbb7d5d63475faea36f5f57683ada3adedef5ddefbdf568ec6fb6d6beaed2c = true := by decide +kernel

theorem closed : (searchMode 12517 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12517
