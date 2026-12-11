import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20773
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[679]? = some 20773 ∧
    ordinaryCells[679]? = some 0x3ffffefffffaba8090dc3e075bef7ff57ffdabab77407fd6bb407df57db5b77d5b1dd6dd5ff6adb768eb68dbd8ebbd6e8e80e8fabbb475b5f7df6a0df7d53ed5d1f6adddef56ebbb1f7d51bea3befaeadb77bb5dbbb7afed7b7bef5dde31bdb7dfbddeff5680dd5f6fb6fab5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20773 0x3ffffefffffaba8090dc3e075bef7ff57ffdabab77407fd6bb407df57db5b77d5b1dd6dd5ff6adb768eb68dbd8ebbd6e8e80e8fabbb475b5f7df6a0df7d53ed5d1f6adddef56ebbb1f7d51bea3befaeadb77bb5dbbb7afed7b7bef5dde31bdb7dfbddeff5680dd5f6fb6fab5b33 = true := by decide +kernel

theorem closed : (searchMode 20773 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20773
