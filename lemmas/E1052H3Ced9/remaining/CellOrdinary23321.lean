import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23321
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[783]? = some 23321 ∧
    ordinaryCells[783]? = some 0x13deb5c0074637abfbfdb401d68df6bd75f6d6dd7a3fdff5d5b6ed1debead1b7b7bd77783f68debd6fb7dbef7d5a375bed8f6db5d5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23321 0x13deb5c0074637abfbfdb401d68df6bd75f6d6dd7a3fdff5d5b6ed1debead1b7b7bd77783f68debd6fb7dbef7d5a375bed8f6db5d5b2a = true := by decide +kernel

theorem closed : (searchMode 23321 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23321
