import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14149
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[419]? = some 14149 ∧
    ordinaryCells[419]? = some 0x76b8fa03ed75b768dd5ebab6df6beaeed1d6d18eeb9ee7a7bf6bfffead76edf58f7ed6fbfafeddeedef7d5a3b1dafb6d6beaed2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14149 0x76b8fa03ed75b768dd5ebab6df6beaeed1d6d18eeb9ee7a7bf6bfffead76edf58f7ed6fbfafeddeedef7d5a3b1dafb6d6beaed2a = true := by decide +kernel

theorem closed : (searchMode 14149 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14149
