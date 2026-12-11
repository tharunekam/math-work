import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9473
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[234]? = some 9473 ∧
    ordinaryCells[234]? = some 0x3c01d77df68ddaeebeaeb683f5ff7fdd5ad76beaed07dadffbfed68fab7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9473 0x3c01d77df68ddaeebeaeb683f5ff7fdd5ad76beaed07dadffbfed68fab7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 9473 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9473
