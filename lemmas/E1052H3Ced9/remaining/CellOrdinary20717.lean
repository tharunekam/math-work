import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20717
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[677]? = some 20717 ∧
    ordinaryCells[677]? = some 0x1e03a3a0edf7df51d77befb7d5a31baeb41d6780e8e8dff5ff7fed5badda3fedebead1b7b7bd777bef7d5a37db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20717 0x1e03a3a0edf7df51d77befb7d5a31baeb41d6780e8e8dff5ff7fed5badda3fedebead1b7b7bd777bef7d5a37db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 20717 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20717
