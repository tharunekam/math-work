import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18553
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[593]? = some 18553 ∧
    ordinaryCells[593]? = some 0x780e3aebadfdfdaddaeebeac1fafffbffeeadb768fed6d1b7b7bd777bef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18553 0x780e3aebadfdfdaddaeebeac1fafffbffeeadb768fed6d1b7b7bd777bef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 18553 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18553
