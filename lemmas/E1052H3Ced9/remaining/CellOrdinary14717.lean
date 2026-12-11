import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14717
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[443]? = some 14717 ∧
    ordinaryCells[443]? = some 0x76b80eebbaebd6fa3feaeb01f6bb5d6c6dd7af5d5b6fb68ebad1bfebd5ddbefb7aeef77bdf568ed7db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14717 0x76b80eebbaebd6fa3feaeb01f6bb5d6c6dd7af5d5b6fb68ebad1bfebd5ddbefb7aeef77bdf568ed7db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 14717 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14717
