import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18521
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[592]? = some 18521 ∧
    ordinaryCells[592]? = some 0x7f6d7001f6bad83f5d5b6b6df5ebea000ed1f5bd6fa831f577aeaed7d77dafabba83ada3b6803b76d7bd75dbea03ded77d476dddf58ed6dbed6efab71b76d7576dd83feb5df5775efada0ed8faeaedbdefafefebfadf6efab6f7bead1db5dedbab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18521 0x7f6d7001f6bad83f5d5b6b6df5ebea000ed1f5bd6fa831f577aeaed7d77dafabba83ada3b6803b76d7bd75dbea03ded77d476dddf58ed6dbed6efab71b76d7576dd83feb5df5775efada0ed8faeaedbdefafefebfadf6efab6f7bead1db5dedbab5b2d = true := by decide +kernel

theorem closed : (searchMode 18521 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18521
