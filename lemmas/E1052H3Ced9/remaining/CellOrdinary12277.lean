import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12277
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[339]? = some 12277 ∧
    ordinaryCells[339]? = some 0x1e00fbea3efaf7d7d47adebdeaed6fbfba83dafad1301baeb5ff6afabadda0f7abadf51b7b7bd777bef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12277 0x1e00fbea3efaf7d7d47adebdeaed6fbfba83dafad1301baeb5ff6afabadda0f7abadf51b7b7bd777bef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 12277 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12277
