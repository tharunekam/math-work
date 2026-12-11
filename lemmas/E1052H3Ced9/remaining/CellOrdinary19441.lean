import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19441
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[625]? = some 19441 ∧
    ordinaryCells[625]? = some 0x1e03efabb5bad7d75affb575dafabb41d6ffb568fab7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19441 0x1e03efabb5bad7d75affb575dafabb41d6ffb568fab7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 19441 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19441
