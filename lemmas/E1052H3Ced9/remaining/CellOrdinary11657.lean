import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11657
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[312]? = some 11657 ∧
    ordinaryCells[312]? = some 0x3ded7dac01f6beaebb5d6c7ebab6c7b4075d68dbeb5eedff6bbbb7bd7bddbfedf63df77bead1af6bfedbab5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11657 0x3ded7dac01f6beaebb5d6c7ebab6c7b4075d68dbeb5eedff6bbbb7bd7bddbfedf63df77bead1af6bfedbab5b2a = true := by decide +kernel

theorem closed : (searchMode 11657 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11657
