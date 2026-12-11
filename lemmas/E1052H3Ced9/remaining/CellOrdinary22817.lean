import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22817
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[763]? = some 22817 ∧
    ordinaryCells[763]? = some 0x1e009aeeb1c6d77beafb6bb4633df47bebed463adbb5dbdf5dbdf5d77affb51beaf5f57683ada3b5bdbdebbbddef7d5a37db6b5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22817 0x1e009aeeb1c6d77beafb6bb4633df47bebed463adbb5dbdf5dbdf5d77affb51beaf5f57683ada3b5bdbdebbbddef7d5a37db6b5b33 = true := by decide +kernel

theorem closed : (searchMode 22817 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22817
