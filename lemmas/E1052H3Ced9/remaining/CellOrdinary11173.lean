import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11173
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[296]? = some 11173 ∧
    ordinaryCells[296]? = some 0xf0001ebefa8dbed75dad01d1d13d6ebd1d76edd77aeadf7fd5ebeaed01febfedff5d7d7fdaea3b6babdbdebbbddef7d5a37db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11173 0xf0001ebefa8dbed75dad01d1d13d6ebd1d76edd77aeadf7fd5ebeaed01febfedff5d7d7fdaea3b6babdbdebbbddef7d5a37db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 11173 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11173
