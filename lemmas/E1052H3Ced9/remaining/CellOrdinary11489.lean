import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11489
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[307]? = some 11489 ∧
    ordinaryCells[307]? = some 0x3d6ee800eebea3a38eebbfd5b0075fdff7daebb76df75f560df5637affffbfffeeadb768fb5b46deddac76b60eddac76b6f7bef5bdbdf7aeef7adedf7ef7dfead01bfb6fab5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11489 0x3d6ee800eebea3a38eebbfd5b0075fdff7daebb76df75f560df5637affffbfffeeadb768fb5b46deddac76b60eddac76b6f7bef5bdbdf7aeef7adedf7ef7dfead01bfb6fab5b2a = true := by decide +kernel

theorem closed : (searchMode 11489 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11489
