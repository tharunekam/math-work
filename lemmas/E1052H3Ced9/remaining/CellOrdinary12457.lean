import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12457
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[349]? = some 12457 ∧
    ordinaryCells[349]? = some 0x1b803feffabbdf57518861baffffbfffea8df5dddbeaedb41dada3aed5ddbbb7aeef77bdf568ed7db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12457 0x1b803feffabbdf57518861baffffbfffea8df5dddbeaedb41dada3aed5ddbbb7aeef77bdf568ed7db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 12457 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12457
