import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20897
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[685]? = some 20897 ∧
    ordinaryCells[685]? = some 0x780fbeaed6fbfeeacf7fdd1effbad7fdabbeeaeb7680037fb5ebd751faaebb5ff7fdbd5d6eb7751b7b7bd777bef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20897 0x780fbeaed6fbfeeacf7fdd1effbad7fdabbeeaeb7680037fb5ebd751faaebb5ff7fdbd5d6eb7751b7b7bd777bef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 20897 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20897
