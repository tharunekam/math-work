import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3389
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[24]? = some 3389 ∧
    ordinaryCells[24]? = some 0x1e03ed75b1e03b76d6db5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3389 0x1e03ed75b1e03b76d6db5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b35 = true := by decide +kernel

theorem closed : (searchMode 3389 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3389
