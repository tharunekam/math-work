import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9157
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[221]? = some 9157 ∧
    ordinaryCells[221]? = some 0x78f7b5f6e8009d01ec1b476a6f51d7fbfeae36ebedf575750430ebaffffbfffeab5d6ed0001bbeada370daed6d7e8000801f5701f3fdffff57fffd775f76ba8dbdbdebbbdf7bead1e8df6dad7d5f6d32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9157 0x78f7b5f6e8009d01ec1b476a6f51d7fbfeae36ebedf575750430ebaffffbfffeab5d6ed0001bbeada370daed6d7e8000801f5701f3fdffff57fffd775f76ba8dbdbdebbbdf7bead1e8df6dad7d5f6d32 = true := by decide +kernel

theorem closed : (searchMode 9157 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9157
