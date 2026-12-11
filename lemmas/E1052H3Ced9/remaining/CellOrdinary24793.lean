import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24793
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[841]? = some 24793 ∧
    ordinaryCells[841]? = some 0x3b5c001eba3a3b5fabfad7fa80fb4000751effabff5aeb63ead8eaf5d5b6fb68ebad1bfebd5ddbefb7aeef77bdf568ed7db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24793 0x3b5c001eba3a3b5fabfad7fa80fb4000751effabff5aeb63ead8eaf5d5b6fb68ebad1bfebd5ddbefb7aeef77bdf568ed7db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 24793 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24793
