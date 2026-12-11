import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18061
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[567]? = some 18061 ∧
    ordinaryCells[567]? = some 0x1e003efabb5f7d683a8dd636375d680e8ebbfebfed41dd46fa83ada3eb756d756b7d7d5da3ad7ad6b7faeb68eb7b7bd777bef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18061 0x1e003efabb5f7d683a8dd636375d680e8ebbfebfed41dd46fa83ada3eb756d756b7d7d5da3ad7ad6b7faeb68eb7b7bd777bef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 18061 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18061
