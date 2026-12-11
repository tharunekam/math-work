import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17921
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[559]? = some 17921 ∧
    ordinaryCells[559]? = some 0x7803befd5d76b6ed76bd76baeaebad7feeadb768ebad1b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17921 0x7803befd5d76b6ed76bd76baeaebad7feeadb768ebad1b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 17921 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17921
