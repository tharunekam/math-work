import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13597
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[397]? = some 13597 ∧
    ordinaryCells[397]? = some 0x1ef5ebeb007f7f575beafbb5fff6afabac768fbfd68fbd5d6fa8dbf5af7debaebbb7af7aef5efbdff63bfbeffb7fdead1d6f6af5f7ddbab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13597 0x1ef5ebeb007f7f575beafbb5fff6afabac768fbfd68fbd5d6fa8dbf5af7debaebbb7af7aef5efbdff63bfbeffb7fdead1d6f6af5f7ddbab5b28 = true := by decide +kernel

theorem closed : (searchMode 13597 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13597
