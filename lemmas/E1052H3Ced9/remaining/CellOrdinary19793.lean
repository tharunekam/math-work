import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19793
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[638]? = some 19793 ∧
    ordinaryCells[638]? = some 0x1fdb5c07df57db5b66c6dd5ff6adb01bdafabaeb6eea3ada31da0ef5eb43eaf7d5d6fa877d7edab5dbb1d6fb6bbdfd7f6ef76f7bead1db5dedbab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19793 0x1fdb5c07df57db5b66c6dd5ff6adb01bdafabaeb6eea3ada31da0ef5eb43eaf7d5d6fa877d7edab5dbb1d6fb6bbdfd7f6ef76f7bead1db5dedbab5b28 = true := by decide +kernel

theorem closed : (searchMode 19793 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19793
