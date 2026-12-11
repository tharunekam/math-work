import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17117
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[531]? = some 17117 ∧
    ordinaryCells[531]? = some 0x1fdb5c07daeb6eadabd756d8edd756eea3ada31d58ef47d071ed6b6b5dbb7d68ff5dbdfd7f7f5fd6fb776f7bead1db5dedbab5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17117 0x1fdb5c07daeb6eadabd756d8edd756eea3ada31d58ef47d071ed6b6b5dbb7d68ff5dbdfd7f7f5fd6fb776f7bead1db5dedbab5b2e = true := by decide +kernel

theorem closed : (searchMode 17117 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17117
