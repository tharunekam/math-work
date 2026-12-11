import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary2861
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[9]? = some 2861 ∧
    ordinaryCells[9]? = some 0x3c007f7f57dadd7ada249ebffed46d1d77fabb680eb1b41adedef5ddeef7bead06fb6d6bb5ded2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 2861 0x3c007f7f57dadd7ada249ebffed46d1d77fabb680eb1b41adedef5ddeef7bead06fb6d6bb5ded2a = true := by decide +kernel

theorem closed : (searchMode 2861 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2861
