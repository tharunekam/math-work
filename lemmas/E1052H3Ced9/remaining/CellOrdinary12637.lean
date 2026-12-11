import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12637
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[356]? = some 12637 ∧
    ordinaryCells[356]? = some 0x3c07daeb6faeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12637 0x3c07daeb6faeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 12637 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12637
