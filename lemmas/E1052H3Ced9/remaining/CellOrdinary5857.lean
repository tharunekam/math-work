import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5857
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[99]? = some 5857 ∧
    ordinaryCells[99]? = some 0x1eb77401f013df8ff6b5747d5d5babadbd5ebede031efc04f7e3fdafffaad800fb5d6c7f5f5affb5626fafb5bfeaeda0eb6836f6fbf6b1fefab68f47d75befdac7fbeadbddfb6f6f7debbbdef56f6fbdef7dfead01bfb6fab5b34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5857 0x1eb77401f013df8ff6b5747d5d5babadbd5ebede031efc04f7e3fdafffaad800fb5d6c7f5f5affb5626fafb5bfeaeda0eb6836f6fbf6b1fefab68f47d75befdac7fbeadbddfb6f6f7debbbdef56f6fbdef7dfead01bfb6fab5b34 = true := by decide +kernel

theorem closed : (searchMode 5857 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5857
