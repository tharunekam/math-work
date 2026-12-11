import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3457
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[27]? = some 3457 ∧
    ordinaryCells[27]? = some 0xc76b80ea3bbfed6d007abf56b1f5f7ed50fabad75b7d77d6ffef6800fbeaf5f5bdafab077af5aeadebd7d5daf6d075dada3db41df7dadd5dbb7dadf7ebbbc758375d6fb463ebf6ef76f7bead1da0ebac7fbff6ffbd7575d7db75bdb6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3457 0xc76b80ea3bbfed6d007abf56b1f5f7ed50fabad75b7d77d6ffef6800fbeaf5f5bdafab077af5aeadebd7d5daf6d075dada3db41df7dadd5dbb7dadf7ebbbc758375d6fb463ebf6ef76f7bead1da0ebac7fbff6ffbd7575d7db75bdb6b5b2b = true := by decide +kernel

theorem closed : (searchMode 3457 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3457
