import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20641
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[674]? = some 20641 ∧
    ordinaryCells[674]? = some 0x37001dbd41f6badbf5d5b7fd5db40075b46eaeedef5ddeef7beaffb501d7db6bef56ed28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20641 0x37001dbd41f6badbf5d5b7fd5db40075b46eaeedef5ddeef7beaffb501d7db6bef56ed28 = true := by decide +kernel

theorem closed : (searchMode 20641 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20641
