import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24677
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[835]? = some 24677 ∧
    ordinaryCells[835]? = some 0x3c0007d58dd5dadfeffabbdf575188676d75ffff7fffd51bebeaed075b475bdbdebbbddef7d5a37db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24677 0x3c0007d58dd5dadfeffabbdf575188676d75ffff7fffd51bebeaed075b475bdbdebbbddef7d5a37db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 24677 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24677
