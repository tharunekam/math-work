import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16433
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[507]? = some 16433 ∧
    ordinaryCells[507]? = some 0x438ea0035d1dd76b6b77401f7d475f7d6b7e8000ee80f5a3ed47daeb5eb5ebfed5badda3feddd7d5a36f6f7aeef1dac75d5e80f5adbfb5f5ddbef7d5a31f6c7dad756ed2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16433 0x438ea0035d1dd76b6b77401f7d475f7d6b7e8000ee80f5a3ed47daeb5eb5ebfed5badda3feddd7d5a36f6f7aeef1dac75d5e80f5adbfb5f5ddbef7d5a31f6c7dad756ed2d = true := by decide +kernel

theorem closed : (searchMode 16433 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16433
