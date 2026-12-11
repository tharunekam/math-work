import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6737
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[135]? = some 6737 ∧
    ordinaryCells[135]? = some 0x13b5c7fd01df56375d6dbaebeae803b4768c1efb7abd7ef5aeebd6fef680fb5dadbf5d5b6ed1f5b46dedef5dde277fab76ffabbfd5bdbbdf7bead01fabd77bf7d7aa6dc6d6f7d18cebbeb7b5bb58dac693bb46f7bdff56df6df6dad7d5f6d2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6737 0x13b5c7fd01df56375d6dbaebeae803b4768c1efb7abd7ef5aeebd6fef680fb5dadbf5d5b6ed1f5b46dedef5dde277fab76ffabbfd5bdbbdf7bead01fabd77bf7d7aa6dc6d6f7d18cebbeb7b5bb58dac693bb46f7bdff56df6df6dad7d5f6d2a = true := by decide +kernel

theorem closed : (searchMode 6737 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6737
