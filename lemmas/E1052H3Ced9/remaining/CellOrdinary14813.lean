import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14813
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[445]? = some 14813 ∧
    ordinaryCells[445]? = some 0xf0006fadbebed77bbea3eb7dfabb5b401dbae00eee8d1f47d7d6d71bebeb5ffbab75bb475fedd75dad1b7b7bd777bef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14813 0xf0006fadbebed77bbea3eb7dfabb5b401dbae00eee8d1f47d7d6d71bebeb5ffbab75bb475fedd75dad1b7b7bd777bef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 14813 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14813
