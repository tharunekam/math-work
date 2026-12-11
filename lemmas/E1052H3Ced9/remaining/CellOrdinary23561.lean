import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23561
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[791]? = some 23561 ∧
    ordinaryCells[791]? = some 0x1e0000eebada31f57f7f57aebfb6b6eaf5d47d75f5fbffebffed5b6ed1debead1b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23561 0x1e0000eebada31f57f7f57aebfb6b6eaf5d47d75f5fbffebffed5b6ed1debead1b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 23561 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23561
