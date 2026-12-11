import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6673
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[132]? = some 6673 ∧
    ordinaryCells[132]? = some 0xf0007d47afb5d76b1dbb5bd7fdff5d58dd6ffabb41dd75a3e8dbdbdebbbddef7d5a37db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6673 0xf0007d47afb5d76b1dbb5bd7fdff5d58dd6ffabb41dd75a3e8dbdbdebbbddef7d5a37db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 6673 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6673
