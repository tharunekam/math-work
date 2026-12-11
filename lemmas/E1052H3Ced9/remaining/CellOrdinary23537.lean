import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23537
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[788]? = some 23537 ∧
    ordinaryCells[788]? = some 0x1e03a3afcff7fffd47769baf77fabfeffaffffb5680060747a03eb583a8746eafab4eb8ead7d7eb5febfffffffeffffffffaadb768ffffffffb6bead1b7b7bd777bef7d5a37db6b5b36 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23537 0x1e03a3afcff7fffd47769baf77fabfeffaffffb5680060747a03eb583a8746eafab4eb8ead7d7eb5febfffffffeffffffffaadb768ffffffffb6bead1b7b7bd777bef7d5a37db6b5b36 = true := by decide +kernel

theorem closed : (searchMode 23537 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23537
