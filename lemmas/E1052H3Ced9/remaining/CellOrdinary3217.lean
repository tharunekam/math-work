import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3217
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[17]? = some 3217 ∧
    ordinaryCells[17]? = some 0xf0006fabfbfa8f5f5776befab7f5f5afaf7d7ffdab6ded76d1d76b68dd5ddbdebbbddef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3217 0xf0006fabfbfa8f5f5776befab7f5f5afaf7d7ffdab6ded76d1d76b68dd5ddbdebbbddef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 3217 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3217
