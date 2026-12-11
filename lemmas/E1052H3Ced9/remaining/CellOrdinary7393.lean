import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7393
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[160]? = some 7393 ∧
    ordinaryCells[160]? = some 0x1e03ed75beafebeb5ff6afabadda2071ddffaffbfed7bd5d6ef51b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7393 0x1e03ed75beafebeb5ff6afabadda2071ddffaffbfed7bd5d6ef51b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 7393 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7393
