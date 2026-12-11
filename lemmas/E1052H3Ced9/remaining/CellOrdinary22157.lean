import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22157
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[743]? = some 22157 ∧
    ordinaryCells[743]? = some 0x3fb6b803afbeaebadfaef7d756dbaddda3ada301f6beaed58fbd5d58ddfead76edd756dbb77bfafeddeedef7d5a3b6bedbab5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22157 0x3fb6b803afbeaebadfaef7d756dbaddda3ada301f6beaed58fbd5d58ddfead76edd756dbb77bfafeddeedef7d5a3b6bedbab5b2c = true := by decide +kernel

theorem closed : (searchMode 22157 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22157
