import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10433
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[268]? = some 10433 ∧
    ordinaryCells[268]? = some 0x1b803feffaadf6b777eafa83efabadbf5ff6adbfeaeda00ef475b46eaeedef5ddeef7bead1d7db6b5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10433 0x1b803feffaadf6b777eafa83efabadbf5ff6adbfeaeda00ef475b46eaeedef5ddeef7bead1d7db6b5b33 = true := by decide +kernel

theorem closed : (searchMode 10433 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10433
