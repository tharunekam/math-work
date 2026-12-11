import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17761
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[555]? = some 17761 ∧
    ordinaryCells[555]? = some 0x37000007df5768edd75d77befad1daeba37575ac7d75a0c0768ed18ff5ff6a0f7dd5b7d77fabb68000ebdfdb5d6ffb6aebaf7f6d75d6bada3aeaeedef5ddeef7beaea03afb6d7d5aed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17761 0x37000007df5768edd75d77befad1daeba37575ac7d75a0c0768ed18ff5ff6a0f7dd5b7d77fabb68000ebdfdb5d6ffb6aebaf7f6d75d6bada3aeaeedef5ddeef7beaea03afb6d7d5aed2c = true := by decide +kernel

theorem closed : (searchMode 17761 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17761
