import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8681
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[204]? = some 8681 ∧
    ordinaryCells[204]? = some 0x3c075d7f6baeb7ebedd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8681 0x3c075d7f6baeb7ebedd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 8681 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8681
