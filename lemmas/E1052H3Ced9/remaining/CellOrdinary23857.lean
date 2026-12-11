import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23857
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[805]? = some 23857 ∧
    ordinaryCells[805]? = some 0xf7b5f6b0000701befa38df7af5ef77d51fd5e83ebed75bdfda03feffabb7beaead0cf5ffff7fffd56d8ebb4076b68dbefdb757bb7fda377db7dedd75ef5ef776ffb7d8f7ddefaba80eadaf6baff6dd5f56ed2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23857 0xf7b5f6b0000701befa38df7af5ef77d51fd5e83ebed75bdfda03feffabb7beaead0cf5ffff7fffd56d8ebb4076b68dbefdb757bb7fda377db7dedd75ef5ef776ffb7d8f7ddefaba80eadaf6baff6dd5f56ed2a = true := by decide +kernel

theorem closed : (searchMode 23857 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23857
