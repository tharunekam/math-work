import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13841
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[409]? = some 13841 ∧
    ordinaryCells[409]? = some 0x7dad803ed76d75b1dafd756dbaf680ebad1b75eedff6bb7bdebdeedff6eebdf77bead1f6bfedbab5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13841 0x7dad803ed76d75b1dafd756dbaf680ebad1b75eedff6bb7bdebdeedff6eebdf77bead1f6bfedbab5b29 = true := by decide +kernel

theorem closed : (searchMode 13841 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13841
