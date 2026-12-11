import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5113
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[80]? = some 5113 ∧
    ordinaryCells[80]? = some 0xeb80003feb407576b7d5df5d75dec0013d6ffa8ebaf6efbfba83efabddf7b7dfdedf7abab18c07db5d756babeb5b5b7a09efabead8dbd7f6affb56dff576d001d6d1babbb7bd777bbdefaba80ebedb5f56ed33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5113 0xeb80003feb407576b7d5df5d75dec0013d6ffa8ebaf6efbfba83efabddf7b7dfdedf7abab18c07db5d756babeb5b5b7a09efabead8dbd7f6affb56dff576d001d6d1babbb7bd777bbdefaba80ebedb5f56ed33 = true := by decide +kernel

theorem closed : (searchMode 5113 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5113
