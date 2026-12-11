import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3413
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[25]? = some 3413 ∧
    ordinaryCells[25]? = some 0x1f6b603feffabadbf5ffff7fffd56dbaf680eb68dbaf76ffb5dbdbdebdeedff6eebdf77bead1f6bfedbab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3413 0x1f6b603feffabadbf5ffff7fffd56dbaf680eb68dbaf76ffb5dbdbdebdeedff6eebdf77bead1f6bfedbab5b28 = true := by decide +kernel

theorem closed : (searchMode 3413 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3413
