import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8741
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[208]? = some 8741 ∧
    ordinaryCells[208]? = some 0x3700001d1befb5ebb75f560fd7fdff756dff576d001f7d5f7d5b46eaeedef5ddeef7beaea03afb6d7d5aed28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8741 0x3700001d1befb5ebb75f560fd7fdff756dff576d001f7d5f7d5b46eaeedef5ddeef7beaea03afb6d7d5aed28 = true := by decide +kernel

theorem closed : (searchMode 8741 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8741
