import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17389
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[541]? = some 17389 ∧
    ordinaryCells[541]? = some 0xed70007daebefad6eb475adb40747463fd756dbb5efad1d6d1befdfbd7abbb7df7d7af6ef77bdf568ed7db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17389 0xed70007daebefad6eb475adb40747463fd756dbb5efad1d6d1befdfbd7abbb7df7d7af6ef77bdf568ed7db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 17389 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17389
