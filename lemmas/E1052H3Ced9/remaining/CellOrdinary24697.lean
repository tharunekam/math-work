import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24697
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[836]? = some 24697 ∧
    ordinaryCells[836]? = some 0xf01f568fab5e03a3a375f7afed401d1befabaed75afd1ebfdff5ff6aebadda0eb746dedef5ddefbdf57501bedb5f56ed31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24697 0xf01f568fab5e03a3a375f7afed401d1befabaed75afd1ebfdff5ff6aebadda0eb746dedef5ddefbdf57501bedb5f56ed31 = true := by decide +kernel

theorem closed : (searchMode 24697 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24697
