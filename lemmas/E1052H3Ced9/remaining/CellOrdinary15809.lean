import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15809
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[483]? = some 15809 ∧
    ordinaryCells[483]? = some 0x7803ed76bad8ebadfaeadb768ebad1b7b7bd777bef7d5a37db6b5b27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15809 0x7803ed76bad8ebadfaeadb768ebad1b7b7bd777bef7d5a37db6b5b27 = true := by decide +kernel

theorem closed : (searchMode 15809 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15809
