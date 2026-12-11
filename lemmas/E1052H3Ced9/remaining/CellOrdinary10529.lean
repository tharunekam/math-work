import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10529
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[272]? = some 10529 ∧
    ordinaryCells[272]? = some 0x7fff7fff56fffffbffab6b774075da03efabb5bad7d75affb575d6bb41d6ffffb568fab7b1b1ade0f5d1ebaeb77d5dedebfb5edefbd777b6b6bdb7dfbddeff5680defb6fab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10529 0x7fff7fff56fffffbffab6b774075da03efabb5bad7d75affb575d6bb41d6ffffb568fab7b1b1ade0f5d1ebaeb77d5dedebfb5edefbd777b6b6bdb7dfbddeff5680defb6fab5b28 = true := by decide +kernel

theorem closed : (searchMode 10529 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10529
