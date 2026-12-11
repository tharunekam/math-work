import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7649
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[169]? = some 7649 ∧
    ordinaryCells[169]? = some 0x1e03efabadbaf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7649 0x1e03efabadbaf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 7649 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7649
