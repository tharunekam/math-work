import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22433
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[751]? = some 22433 ∧
    ordinaryCells[751]? = some 0x3c07df575bea3758ebaeb5ff6afabadda0f7abadf51b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22433 0x3c07df575bea3758ebaeb5ff6afabadda0f7abadf51b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 22433 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22433
