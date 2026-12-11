import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14177
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[421]? = some 14177 ∧
    ordinaryCells[421]? = some 0x3700741ff7fd5defab68675d7fffdffff55b7fd5da00fd5aefab7fabfeffb7af7aae8eb68dd5ddbdebbbddef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14177 0x3700741ff7fd5defab68675d7fffdffff55b7fd5da00fd5aefab7fabfeffb7af7aae8eb68dd5ddbdebbbddef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 14177 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14177
