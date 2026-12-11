import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7937
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[177]? = some 7937 ∧
    ordinaryCells[177]? = some 0x3c01f57563efabb5b1d7fd57f5f5affb56fafabb47d6f7dd75d7fd5d6d1d6bdbdebbbddef7d5a37db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7937 0x3c01f57563efabb5b1d7fd57f5f5affb56fafabb47d6f7dd75d7fd5d6d1d6bdbdebbbddef7d5a37db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 7937 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7937
