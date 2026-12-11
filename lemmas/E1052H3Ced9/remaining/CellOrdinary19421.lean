import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19421
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[622]? = some 19421 ∧
    ordinaryCells[622]? = some 0x780efb475f6d6fd1d689effaeadd6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19421 0x780efb475f6d6fd1d689effaeadd6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 19421 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19421
