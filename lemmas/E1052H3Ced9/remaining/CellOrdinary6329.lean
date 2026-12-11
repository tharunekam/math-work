import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6329
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[118]? = some 6329 ∧
    ordinaryCells[118]? = some 0xf01f7d5dadfd5f76babfabad7680ffb7fbfffebd5d7fdbab7f51b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6329 0xf01f7d5dadfd5f76babfabad7680ffb7fbfffebd5d7fdbab7f51b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 6329 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6329
