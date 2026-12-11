import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24821
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[843]? = some 24821 ∧
    ordinaryCells[843]? = some 0x3c07fdff576f7d5d5a186ebfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24821 0x3c07fdff576f7d5d5a186ebfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 24821 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24821
