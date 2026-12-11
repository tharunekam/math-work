import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12781
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[364]? = some 12781 ∧
    ordinaryCells[364]? = some 0x371f7a03efabb5b7f5f5affb56df6bb68eb68ddabbb7bd777bbdefab476db1dafb6d6beaed28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12781 0x371f7a03efabb5b7f5f5affb56df6bb68eb68ddabbb7bd777bbdefab476db1dafb6d6beaed28 = true := by decide +kernel

theorem closed : (searchMode 12781 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12781
