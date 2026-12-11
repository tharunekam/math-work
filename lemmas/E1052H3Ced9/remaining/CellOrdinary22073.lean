import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22073
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[737]? = some 22073 ∧
    ordinaryCells[737]? = some 0x3c07daeb7d5faeafabadda0f7abadf51b7b7bd777bef7d5a37db6b5b27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22073 0x3c07daeb7d5faeafabadda0f7abadf51b7b7bd777bef7d5a37db6b5b27 = true := by decide +kernel

theorem closed : (searchMode 22073 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22073
