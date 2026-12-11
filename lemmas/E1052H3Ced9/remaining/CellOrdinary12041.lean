import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12041
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[328]? = some 12041 ∧
    ordinaryCells[328]? = some 0xf007daf5418c01d06003d4076d76c18debfb4007daeb63f5d5bbfeaeda0eb683eaeeb6d7a36f6f7aeef77bdf57501bedb5f56ed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12041 0xf007daf5418c01d06003d4076d76c18debfb4007daeb63f5d5bbfeaeda0eb683eaeeb6d7a36f6f7aeef77bdf57501bedb5f56ed2f = true := by decide +kernel

theorem closed : (searchMode 12041 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12041
