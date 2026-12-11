import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10589
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[273]? = some 10589 ∧
    ordinaryCells[273]? = some 0x1e03ed75badf5aeafb57aeaed76beaed007faf55d6d1f56bdbdebbbddef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10589 0x1e03ed75badf5aeafb57aeaed76beaed007faf55d6d1f56bdbdebbbddef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 10589 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10589
