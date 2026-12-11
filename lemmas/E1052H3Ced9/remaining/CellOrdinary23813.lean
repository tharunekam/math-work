import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23813
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[803]? = some 23813 ∧
    ordinaryCells[803]? = some 0xf01daff7fd5dbdf5756e83a9ebfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23813 0xf01daff7fd5dbdf5756e83a9ebfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 23813 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23813
