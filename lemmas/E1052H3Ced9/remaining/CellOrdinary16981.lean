import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16981
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[524]? = some 16981 ∧
    ordinaryCells[524]? = some 0x780000d80fa80ed81aeb7d77edf777fd46edbaffbfeeac1d5e83ad77d66fb66fb7deeefffeffffbfffeab6dda3efab68dbdbdebbbdf7beaea037db6beaeaed38 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16981 0x780000d80fa80ed81aeb7d77edf777fd46edbaffbfeeac1d5e83ad77d66fb66fb7deeefffeffffbfffeab6dda3efab68dbdbdebbbdf7beaea037db6beaeaed38 = true := by decide +kernel

theorem closed : (searchMode 16981 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16981
