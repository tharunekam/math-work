import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22153
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[742]? = some 22153 ∧
    ordinaryCells[742]? = some 0x1ddaddd0010ded71daef8ed77df6b68e89ef7d5b5b01f7d5dadbeddb5ff6adb768eb68dbdbaedd0775dbaf76df7afed7b7bef5ddefdbefdefbfd5a0375fb6fab5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22153 0x1ddaddd0010ded71daef8ed77df6b68e89ef7d5b5b01f7d5dadbeddb5ff6adb768eb68dbdbaedd0775dbaf76df7afed7b7bef5ddefdbefdefbfd5a0375fb6fab5b2c = true := by decide +kernel

theorem closed : (searchMode 22153 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22153
