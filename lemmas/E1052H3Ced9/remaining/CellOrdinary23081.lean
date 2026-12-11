import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23081
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[774]? = some 23081 ∧
    ordinaryCells[774]? = some 0x7803efabb58c7aeddb5ff6a31bdb6beaed075b401f58faddbeffabb5f7adbb5bdbdebbbddef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23081 0x7803efabb58c7aeddb5ff6a31bdb6beaed075b401f58faddbeffabb5f7adbb5bdbdebbbddef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 23081 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23081
