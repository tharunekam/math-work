import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5653
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[91]? = some 5653 ∧
    ordinaryCells[91]? = some 0xf01f6bad8ebac6baeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5653 0xf01f6bad8ebac6baeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 5653 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5653
