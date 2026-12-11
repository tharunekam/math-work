import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9497
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[235]? = some 9497 ∧
    ordinaryCells[235]? = some 0x1b80000ed5b5f6bafb7df6d6fd1d0747475d6ebfd756dff576d001d6d1babbb7bd777bbdefaba80ebedb5f56ed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9497 0x1b80000ed5b5f6bafb7df6d6fd1d0747475d6ebfd756dff576d001d6d1babbb7bd777bbdefaba80ebedb5f56ed2f = true := by decide +kernel

theorem closed : (searchMode 9497 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9497
