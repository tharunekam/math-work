import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17401
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[542]? = some 17401 ∧
    ordinaryCells[542]? = some 0xed7001f7d5dad8e8eb5d75affb56dbb5efad1d6d1befdfbd7abbb7df7d7af6ef77bdf568ed7db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17401 0xed7001f7d5dad8e8eb5d75affb56dbb5efad1d6d1befdfbd7abbb7df7d7af6ef77bdf568ed7db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 17401 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17401
