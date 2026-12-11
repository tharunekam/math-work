import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19861
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[641]? = some 19861 ∧
    ordinaryCells[641]? = some 0xdc0001d6befabedafbeb5b3636ea0e8ec76eddfebfed5b7fd5db40075b46eaeedef5ddeef7bead1d7db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19861 0xdc0001d6befabedafbeb5b3636ea0e8ec76eddfebfed5b7fd5db40075b46eaeedef5ddeef7bead1d7db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 19861 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19861
