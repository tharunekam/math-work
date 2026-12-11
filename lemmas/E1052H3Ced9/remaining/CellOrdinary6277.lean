import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6277
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[116]? = some 6277 ∧
    ordinaryCells[116]? = some 0x1e03feffabbdf5756e0377a0eb1bbd6bfffeffffaadb768ed6d1b7b7bd777bef7d5a0df6dad76bed32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6277 0x1e03feffabbdf5756e0377a0eb1bbd6bfffeffffaadb768ed6d1b7b7bd777bef7d5a0df6dad76bed32 = true := by decide +kernel

theorem closed : (searchMode 6277 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6277
