import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7789
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[173]? = some 7789 ∧
    ordinaryCells[173]? = some 0xf1ba3f6b5dea03af7ae37b7680fbeaeb63eaebeaeb5b6bfed5b6ed1d6d1b7b7bd777bef7d5d41db5ed1bedb5f56ed35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7789 0xf1ba3f6b5dea03af7ae37b7680fbeaeb63eaebeaeb5b6bfed5b6ed1d6d1b7b7bd777bef7d5d41db5ed1bedb5f56ed35 = true := by decide +kernel

theorem closed : (searchMode 7789 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7789
