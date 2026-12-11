import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16421
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[506]? = some 16421 ∧
    ordinaryCells[506]? = some 0x3c01f7d475eaf8eafaeb7d5dafab75aeb5ebabd6bfeffbfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16421 0x3c01f7d475eaf8eafaeb7d5dafab75aeb5ebabd6bfeffbfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 16421 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16421
