import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10861
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[284]? = some 10861 ∧
    ordinaryCells[284]? = some 0x3c07df576b6f575d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10861 0x3c07df576b6f575d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 10861 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10861
