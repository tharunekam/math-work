import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8293
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[191]? = some 8293 ∧
    ordinaryCells[191]? = some 0x10e003af6da3f6b5e80fbeaed6debd757ad7fdab6dda3ada36f6f7aeef077ab1aef58f7f6898f537dbdbaffb5f7bead18fb60fded7bead756ed2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8293 0x10e003af6da3f6b5e80fbeaed6debd757ad7fdab6dda3ada36f6f7aeef077ab1aef58f7f6898f537dbdbaffb5f7bead18fb60fded7bead756ed2b = true := by decide +kernel

theorem closed : (searchMode 8293 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8293
