import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9697
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[243]? = some 9697 ∧
    ordinaryCells[243]? = some 0xeb80fbeafedadbebaebad7fdab63feabaf001bb47bf6fbd7dad1d6d1bfef7d5776fbdbb7aeef77bdf568ed7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9697 0xeb80fbeafedadbebaebad7fdab63feabaf001bb47bf6fbd7dad1d6d1bfef7d5776fbdbb7aeef77bdf568ed7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 9697 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9697
