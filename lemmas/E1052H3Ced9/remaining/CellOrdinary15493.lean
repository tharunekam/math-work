import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15493
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[472]? = some 15493 ∧
    ordinaryCells[472]? = some 0xed70075d7effbfeffabefabead0eba3aeb5ffff7fffdffff7fffd56d8dd6f68eb68c7bf7efdadaeeddb7dfd7f6ef77bdf568ed7db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15493 0xed70075d7effbfeffabefabead0eba3aeb5ffff7fffdffff7fffd56d8dd6f68eb68c7bf7efdadaeeddb7dfd7f6ef77bdf568ed7db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 15493 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15493
