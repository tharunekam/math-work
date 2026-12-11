import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19181
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[612]? = some 19181 ∧
    ordinaryCells[612]? = some 0x1e003ed75bd41faeadb7b5dafabd7d5da0e80273fd7fdffff56f51edb5d5ddbdebbbddef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19181 0x1e003ed75bd41faeadb7b5dafabd7d5da0e80273fd7fdffff56f51edb5d5ddbdebbbddef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 19181 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19181
