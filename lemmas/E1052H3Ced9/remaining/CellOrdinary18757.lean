import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18757
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[600]? = some 18757 ∧
    ordinaryCells[600]? = some 0x3c07daeb6f57aeadb768eb6d1b7b7bd777bef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18757 0x3c07daeb6f57aeadb768eb6d1b7b7bd777bef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 18757 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18757
