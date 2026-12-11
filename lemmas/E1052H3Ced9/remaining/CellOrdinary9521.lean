import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9521
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[236]? = some 9521 ∧
    ordinaryCells[236]? = some 0x3c01f7d5f6d6eb5d6d06c1b757fdabaed7d5da0eb1bbbdeffab47d5bdbdebbbdf7beafb501bedb5f56ed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9521 0x3c01f7d5f6d6eb5d6d06c1b757fdabaed7d5da0eb1bbbdeffab47d5bdbdebbbdf7beafb501bedb5f56ed2f = true := by decide +kernel

theorem closed : (searchMode 9521 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9521
