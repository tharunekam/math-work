import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19597
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[631]? = some 19597 ∧
    ordinaryCells[631]? = some 0x3c01edebbdf7d5f5ae0deebedf6d7d5833b1ffff7fffdd5b6eaffbfeffb56dbb47df56d1b7b7bd777bef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19597 0x3c01edebbdf7d5f5ae0deebedf6d7d5833b1ffff7fffdd5b6eaffbfeffb56dbb47df56d1b7b7bd777bef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 19597 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19597
