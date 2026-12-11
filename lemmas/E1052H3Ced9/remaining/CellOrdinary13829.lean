import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13829
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[408]? = some 13829 ∧
    ordinaryCells[408]? = some 0xed707407df576daeb637d636eb5d5b6fb68ebad1bfebd5ddbefb7aeef77bdf568ed7db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13829 0xed707407df576daeb637d636eb5d5b6fb68ebad1bfebd5ddbefb7aeef77bdf568ed7db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 13829 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13829
