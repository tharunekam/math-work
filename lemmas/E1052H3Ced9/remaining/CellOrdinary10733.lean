import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10733
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[279]? = some 10733 ∧
    ordinaryCells[279]? = some 0xf7b5f6b01f7d5d6eb7d6bd7affb576bb5f51ed0001f5f55ed6f5aff5aeb68fab5defdad7bb7fdafabeb77beeb6f7af7bb7fdbec7beef7d5a0ffab6bdadfedbab5b34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10733 0xf7b5f6b01f7d5d6eb7d6bd7affb576bb5f51ed0001f5f55ed6f5aff5aeb68fab5defdad7bb7fdafabeb77beeb6f7af7bb7fdbec7beef7d5a0ffab6bdadfedbab5b34 = true := by decide +kernel

theorem closed : (searchMode 10733 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10733
