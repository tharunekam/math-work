import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13877
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[411]? = some 13877 ∧
    ordinaryCells[411]? = some 0xf001defa8fb5d6d0074746f57aeadd6ed1ff6ebaed751b7b7bd777bef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13877 0xf001defa8fb5d6d0074746f57aeadd6ed1ff6ebaed751b7b7bd777bef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 13877 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13877
