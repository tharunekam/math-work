import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21613
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[715]? = some 21613 ∧
    ordinaryCells[715]? = some 0x1e000c4f7fdff7fd4776bbaeb75d775f51d7a3b5badbebd5d5f6bf5a03f5ffff7fffdffff7fffd57fdff55d75aed7d5da000e8fad75be8dfe8def7fdff6bfaafb5dad1f56bdbdebbbddef7d5a37db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21613 0x1e000c4f7fdff7fd4776bbaeb75d775f51d7a3b5badbebd5d5f6bf5a03f5ffff7fffdffff7fffd57fdff55d75aed7d5da000e8fad75be8dfe8def7fdff6bfaafb5dad1f56bdbdebbbddef7d5a37db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 21613 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21613
