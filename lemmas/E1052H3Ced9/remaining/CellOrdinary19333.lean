import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19333
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[619]? = some 19333 ∧
    ordinaryCells[619]? = some 0x1e003ada3ab5fe3ad7bfeaed7d5bebad7fdffff7fdffff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19333 0x1e003ada3ab5fe3ad7bfeaed7d5bebad7fdffff7fdffff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 19333 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19333
