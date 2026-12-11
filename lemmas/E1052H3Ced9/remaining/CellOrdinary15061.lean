import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15061
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[452]? = some 15061 ∧
    ordinaryCells[452]? = some 0x78003eac18dfefffafffb568dd6eb1f6bad8ffa8c6f5d5bebeaed075d6d1d6bdbdebbbddef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15061 0x78003eac18dfefffafffb568dd6eb1f6bad8ffa8c6f5d5bebeaed075d6d1d6bdbdebbbddef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 15061 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15061
