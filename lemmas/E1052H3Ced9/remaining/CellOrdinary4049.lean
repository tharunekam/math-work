import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4049
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[41]? = some 4049 ∧
    ordinaryCells[41]? = some 0x1b8d89b5f7fadf5b53afef549b5baf6ed001bdf57df5d5b07df576b6fbb5ff6adbfeaed01db75a3ada375776f7aeef77bdf5683ed1bedb5f56ed28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4049 0x1b8d89b5f7fadf5b53afef549b5baf6ed001bdf57df5d5b07df576b6fbb5ff6adbfeaed01db75a3ada375776f7aeef77bdf5683ed1bedb5f56ed28 = true := by decide +kernel

theorem closed : (searchMode 4049 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4049
