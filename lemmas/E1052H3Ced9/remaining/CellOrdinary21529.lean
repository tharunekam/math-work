import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21529
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[711]? = some 21529 ∧
    ordinaryCells[711]? = some 0x7800e8c75d6f8f7df68375f576bbb75d775f7fab000768daf47fbfeffbfeffbfeeadb768ffbfeaead1b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21529 0x7800e8c75d6f8f7df68375f576bbb75d775f7fab000768daf47fbfeffbfeffbfeeadb768ffbfeaead1b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 21529 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21529
