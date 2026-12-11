import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19073
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[608]? = some 19073 ∧
    ordinaryCells[608]? = some 0x3ae000c01375d5efbb3bbeeef7fa800c6ebdeef886eb7df7edf7fbff6aead081b06036fb57fffdffff55b0001d001d40375affab5ed76da3b5b46ed5ddbbb7aeef77bdf568ed7db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19073 0x3ae000c01375d5efbb3bbeeef7fa800c6ebdeef886eb7df7edf7fbff6aead081b06036fb57fffdffff55b0001d001d40375affab5ed76da3b5b46ed5ddbbb7aeef77bdf568ed7db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 19073 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19073
