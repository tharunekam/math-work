import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6397
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[121]? = some 6397 ∧
    ordinaryCells[121]? = some 0xf01f6badf571b6d757d5d6ed1d6d1b7b7bd777bef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6397 0xf01f6badf571b6d757d5d6ed1d6d1b7b7bd777bef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 6397 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6397
