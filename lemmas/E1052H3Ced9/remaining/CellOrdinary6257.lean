import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6257
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[114]? = some 6257 ∧
    ordinaryCells[114]? = some 0x78003df7df575f560fd7fdff7fdab75ebeaed075b476babdbdebbbddef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6257 0x78003df7df575f560fd7fdff7fdab75ebeaed075b476babdbdebbbddef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 6257 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6257
