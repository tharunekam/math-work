import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3313
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[21]? = some 3313 ∧
    ordinaryCells[21]? = some 0x780fbeaed6efbfabfafad7fdabfeaffad7d5da00def51ff7fdbd5d636df6eeeeeffabfd4756bdbdebbbddef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3313 0x780fbeaed6efbfabfafad7fdabfeaffad7d5da00def51ff7fdbd5d636df6eeeeeffabfd4756bdbdebbbddef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 3313 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3313
