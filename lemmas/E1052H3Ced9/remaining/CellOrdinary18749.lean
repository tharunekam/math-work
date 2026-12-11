import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18749
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[599]? = some 18749 ∧
    ordinaryCells[599]? = some 0x3a89efffa3adddaffb5dda80003018f4751ef7df47fdffb7d683d1ebafdfaafed75ebd77ac007df51d1babbb5f7d5daeb603ed476fb5ee8eb831d7d44ebebedf6d7ebfed5b63b4075b46d3ddef476fbd6d7bd7776bdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18749 0x3a89efffa3adddaffb5dda80003018f4751ef7df47fdffb7d683d1ebafdfaafed75ebd77ac007df51d1babbb5f7d5daeb603ed476fb5ee8eb831d7d44ebebedf6d7ebfed5b63b4075b46d3ddef476fbd6d7bd7776bdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b35 = true := by decide +kernel

theorem closed : (searchMode 18749 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18749
