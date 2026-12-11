import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13009
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[374]? = some 13009 ∧
    ordinaryCells[374]? = some 0x78fa003fbfabb5b01301baeb5fff6add7afabb41d6d1daeaf6f7aeef77bdf568ec6fb6d6beaed2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13009 0x78fa003fbfabb5b01301baeb5fff6add7afabb41d6d1daeaf6f7aeef77bdf568ec6fb6d6beaed2b = true := by decide +kernel

theorem closed : (searchMode 13009 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13009
