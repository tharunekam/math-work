import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18269
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[577]? = some 18269 ∧
    ordinaryCells[577]? = some 0x3c01c6fd6ffbeffabbdf57d5b6faa186ebfeffffbffff55df576beaed000000001b00000138db00000001000204f1cdb6bffffffd4400e077c075b73aebf0001003dffff4777fbfdffff7fffdffff7fffd576b1fb6fffffff7fffffffd56fa8fab7b7bd777bef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18269 0x3c01c6fd6ffbeffabbdf57d5b6faa186ebfeffffbffff55df576beaed000000001b00000138db00000001000204f1cdb6bffffffd4400e077c075b73aebf0001003dffff4777fbfdffff7fffdffff7fffd576b1fb6fffffff7fffffffd56fa8fab7b7bd777bef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 18269 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18269
