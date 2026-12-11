import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10093
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[255]? = some 10093 ∧
    ordinaryCells[255]? = some 0x3c07df576b6fadaeb47d5aeba375d6bfed5b1ed76da3ada375776eef5ddeef7bead1d7db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10093 0x3c07df576b6fadaeb47d5aeba375d6bfed5b1ed76da3ada375776eef5ddeef7bead1d7db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 10093 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10093
