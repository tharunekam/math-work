import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4909
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[70]? = some 4909 ∧
    ordinaryCells[70]? = some 0x7800036b76f7a37befb57befb506db5f7d5f6d01ebf06eefbe83befbf7befad1b5daff7fdd4736eea000030013db5b41d1d8ec6e8dddef5ff6afabdf7575bb4013ebbfd7fdaebb5d46dedef5ddefbdf56837db6b5f5b5ded30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4909 0x7800036b76f7a37befb57befb506db5f7d5f6d01ebf06eefbe83befbf7befad1b5daff7fdd4736eea000030013db5b41d1d8ec6e8dddef5ff6afabdf7575bb4013ebbfd7fdaebb5d46dedef5ddefbdf56837db6b5f5b5ded30 = true := by decide +kernel

theorem closed : (searchMode 4909 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4909
