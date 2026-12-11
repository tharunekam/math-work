import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8837
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[211]? = some 8837 ∧
    ordinaryCells[211]? = some 0xfefeed77b580fb5d6f5d75eb5faeaed76bea3adda00f575b47d5a35ebf6d001bd47df683bbebfaadd5fafdbf6f6adc7df68eefafeadd5f6f6adb7dfed006f41df7d7fd6bb5ef47fdff56eaddaef7f77f6dfff7ffefdbec7bbddefab406ed1daeedb77df5bab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8837 0xfefeed77b580fb5d6f5d75eb5faeaed76bea3adda00f575b47d5a35ebf6d001bd47df683bbebfaadd5fafdbf6f6adc7df68eefafeadd5f6f6adb7dfed006f41df7d7fd6bb5ef47fdff56eaddaef7f77f6dfff7ffefdbec7bbddefab406ed1daeedb77df5bab5b28 = true := by decide +kernel

theorem closed : (searchMode 8837 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8837
