import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14629
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[438]? = some 14629 ∧
    ordinaryCells[438]? = some 0x1e03efabadfd5faeafeaeb7680278f7abaeb7f51b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14629 0x1e03efabadfd5faeafeaeb7680278f7abaeb7f51b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 14629 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14629
