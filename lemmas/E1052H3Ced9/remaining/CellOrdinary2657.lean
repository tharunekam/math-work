import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary2657
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[1]? = some 2657 ∧
    ordinaryCells[1]? = some 0x7ff6b7ffdadaddd01d7680fbeaed6fb56f76beddbabfed4776bad7683feab47abab75b47d5bdbb6edbc7a3aef5d7daeed631eb6eeebed7d5dedebfb5edefbd777baebdb7def7beff56803060eeeb6f506ebafaaed6efb6fab5f5b5ded2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 2657 0x7ff6b7ffdadaddd01d7680fbeaed6fb56f76beddbabfed4776bad7683feab47abab75b47d5bdbb6edbc7a3aef5d7daeed631eb6eeebed7d5dedebfb5edefbd777baebdb7def7beff56803060eeeb6f506ebafaaed6efb6fab5f5b5ded2d = true := by decide +kernel

theorem closed : (searchMode 2657 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2657
