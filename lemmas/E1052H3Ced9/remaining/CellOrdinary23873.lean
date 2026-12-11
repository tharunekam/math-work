import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23873
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[806]? = some 23873 ∧
    ordinaryCells[806]? = some 0x3c060eb7ad6bd7fdff5fdbbbbfd404f1fedfeffaeffbfeffb6fbf6aead09fe8813d1febfeabfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23873 0x3c060eb7ad6bd7fdff5fdbbbbfd404f1fedfeffaeffbfeffb6fbf6aead09fe8813d1febfeabfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 23873 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23873
