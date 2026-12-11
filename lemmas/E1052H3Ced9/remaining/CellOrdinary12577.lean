import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12577
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[353]? = some 12577 ∧
    ordinaryCells[353]? = some 0x1e3e80fbeaed6df7aef5abfed5b1ebdaeda3ada375776f7aeef77bdf568ec6fb6d6beaed28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12577 0x1e3e80fbeaed6df7aef5abfed5b1ebdaeda3ada375776f7aeef77bdf568ec6fb6d6beaed28 = true := by decide +kernel

theorem closed : (searchMode 12577 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12577
