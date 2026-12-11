import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18181
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[573]? = some 18181 ∧
    ordinaryCells[573]? = some 0xdc0007bef7fd5d756fd7fffdffff55b7fd5db40075b46eaeedef5ddeef7bead1d7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18181 0xdc0007bef7fd5d756fd7fffdffff55b7fd5db40075b46eaeedef5ddeef7bead1d7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 18181 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18181
