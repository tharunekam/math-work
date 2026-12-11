import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22541
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[755]? = some 22541 ∧
    ordinaryCells[755]? = some 0x207afffd41eafdfbf50007a3b7dab3b7dab3d4c1fffffffeadeb7adc07afbfd6fadf7bfb680fb5d6debd756dbb475b46dedef5dde0f7b46bfeadedfdedf6fbdf568c701b63dfb5f6adf6ddb5d5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22541 0x207afffd41eafdfbf50007a3b7dab3b7dab3d4c1fffffffeadeb7adc07afbfd6fadf7bfb680fb5d6debd756dbb475b46dedef5dde0f7b46bfeadedfdedf6fbdf568c701b63dfb5f6adf6ddb5d5b2a = true := by decide +kernel

theorem closed : (searchMode 22541 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22541
