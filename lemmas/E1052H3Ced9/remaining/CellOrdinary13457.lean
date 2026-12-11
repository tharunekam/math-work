import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13457
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[390]? = some 13457 ∧
    ordinaryCells[390]? = some 0xf001d463df7da31baebbafbefb7d5a0dd6d7ae8e89e3fdff5ff7fdd5badda3fef7df6bead1b7b7bd777bef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13457 0xf001d463df7da31baebbafbefb7d5a0dd6d7ae8e89e3fdff5ff7fdd5badda3fef7df6bead1b7b7bd777bef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 13457 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13457
