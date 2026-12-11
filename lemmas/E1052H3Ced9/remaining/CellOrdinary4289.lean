import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4289
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[50]? = some 4289 ∧
    ordinaryCells[50]? = some 0xfedae03ed76b6fd756d8ed6eea3ada3007faef5a89031bdaf5f56b5dbb747d5dbdfd7f7f5fd6fb776f7bead1db5dedbab5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4289 0xfedae03ed76b6fd756d8ed6eea3ada3007faef5a89031bdaf5f56b5dbb747d5dbdfd7f7f5fd6fb776f7bead1db5dedbab5b2e = true := by decide +kernel

theorem closed : (searchMode 4289 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4289
