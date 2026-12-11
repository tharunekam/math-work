import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7529
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[164]? = some 7529 ∧
    ordinaryCells[164]? = some 0x1e03ed75b71b6d756dbb475d6d1b7b7bd777bef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7529 0x1e03ed75b71b6d756dbb475d6d1b7b7bd777bef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 7529 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7529
