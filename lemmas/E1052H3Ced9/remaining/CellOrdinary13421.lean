import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13421
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[388]? = some 13421 ∧
    ordinaryCells[388]? = some 0x7dad80fb5d6dfaeadb75ed01d6d1b75eedff68dbdbdebdeedff6eebdf77bead1f6bfedbab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13421 0x7dad80fb5d6dfaeadb75ed01d6d1b75eedff68dbdbdebdeedff6eebdf77bead1f6bfedbab5b28 = true := by decide +kernel

theorem closed : (searchMode 13421 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13421
