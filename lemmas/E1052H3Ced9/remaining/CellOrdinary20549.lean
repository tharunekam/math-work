import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20549
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[672]? = some 20549 ∧
    ordinaryCells[672]? = some 0x780fb5d6f57476bb5af5d5badda3a031b6ffaffb56f51b7b7bd777bef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20549 0x780fb5d6f57476bb5af5d5badda3a031b6ffaffb56f51b7b7bd777bef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 20549 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20549
