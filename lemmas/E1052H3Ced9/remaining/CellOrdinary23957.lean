import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23957
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[811]? = some 23957 ∧
    ordinaryCells[811]? = some 0x780ebed75d6f57aebdf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23957 0x780ebed75d6f57aebdf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 23957 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23957
