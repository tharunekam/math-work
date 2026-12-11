import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21649
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[717]? = some 21649 ∧
    ordinaryCells[717]? = some 0x1f5bb5bba00ed76b5800fbeaed6c7d75affb5637fd5db41d6d06dedda3b41d768ed7bbfd6fbeeb7debfb5edefbd777beafabdb7def7beff5680df6adadfb6fab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21649 0x1f5bb5bba00ed76b5800fbeaed6c7d75affb5637fd5db41d6d06dedda3b41d768ed7bbfd6fbeeb7debfb5edefbd777beafabdb7def7beff5680df6adadfb6fab5b28 = true := by decide +kernel

theorem closed : (searchMode 21649 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21649
