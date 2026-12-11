import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6029
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[106]? = some 6029 ∧
    ordinaryCells[106]? = some 0x3c00777df7d476bf77df7d7d5afab7abbb401d5d1d5d180faea3ebff547a8ff5ff7fdff6add6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6029 0x3c00777df7d476bf77df7d7d5afab7abbb401d5d1d5d180faea3ebff547a8ff5ff7fdff6add6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 6029 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6029
