import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18869
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[603]? = some 18869 ∧
    ordinaryCells[603]? = some 0x1e03ed75b75f5af5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18869 0x1e03ed75b75f5af5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 18869 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18869
