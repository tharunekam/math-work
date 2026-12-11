import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23789
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[801]? = some 23789 ∧
    ordinaryCells[801]? = some 0x1ffff7fffd75ddbffefeb776fafbaf5d6f5800fb5d631bebd6d7aea37d7fd5d776fa8edb4000758ea275e83a38e3addbdef5075b475dab809d7a38eb77abdf6f7a03f5db41fbf6bebeb5b68eaf5df7daef77beaeedebbefbeaddfdfedeffb1dd6eaddfbeffb7fdead07747d776b1ebbb6ed8e8df5ddbeafabeedbab5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23789 0x1ffff7fffd75ddbffefeb776fafbaf5d6f5800fb5d631bebd6d7aea37d7fd5d776fa8edb4000758ea275e83a38e3addbdef5075b475dab809d7a38eb77abdf6f7a03f5db41fbf6bebeb5b68eaf5df7daef77beaeedebbefbeaddfdfedeffb1dd6eaddfbeffb7fdead07747d776b1ebbb6ed8e8df5ddbeafabeedbab5b30 = true := by decide +kernel

theorem closed : (searchMode 23789 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23789
