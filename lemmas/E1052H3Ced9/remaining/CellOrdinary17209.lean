import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17209
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[534]? = some 17209 ∧
    ordinaryCells[534]? = some 0x1b8000fefeafb6b6fbbabffed5b7fd5db40075b46eaeedef5ddeef7bead1d7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17209 0x1b8000fefeafb6b6fbbabffed5b7fd5db40075b46eaeedef5ddeef7bead1d7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 17209 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17209
