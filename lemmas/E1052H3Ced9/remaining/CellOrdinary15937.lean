import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15937
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[489]? = some 15937 ∧
    ordinaryCells[489]? = some 0x1b8fa00eedafbea3aeeed7fdff575d60003b80e38ea03a3acebfaf5ebedff6add7daeda3ada375776f7aeef77bdf568e3afb6d6beaed2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15937 0x1b8fa00eedafbea3aeeed7fdff575d60003b80e38ea03a3acebfaf5ebedff6add7daeda3ada375776f7aeef77bdf568e3afb6d6beaed2b = true := by decide +kernel

theorem closed : (searchMode 15937 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15937
