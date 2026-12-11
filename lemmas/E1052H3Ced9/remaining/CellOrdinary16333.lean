import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16333
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[502]? = some 16333 ∧
    ordinaryCells[502]? = some 0x1dae00daebed75d71fafb75075d6db68dadbebea0f7d7fdff51beb7b41d75b475f7efdeb6bbb777dfd7f6ef77bdf568ed7db6b5b35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16333 0x1dae00daebed75d71fafb75075d6db68dadbebea0f7d7fdff51beb7b41d75b475f7efdeb6bbb777dfd7f6ef77bdf568ed7db6b5b35 = true := by decide +kernel

theorem closed : (searchMode 16333 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16333
