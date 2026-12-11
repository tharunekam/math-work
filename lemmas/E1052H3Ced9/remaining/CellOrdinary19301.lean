import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19301
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[617]? = some 19301 ∧
    ordinaryCells[617]? = some 0xfedae00fb5d631db476b5eba8c1d77aed75d7afabeafb5bba83ada3eb6bebbb7bdad76edd76bbdfd7f6ef76f7bead1db5dedbab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19301 0xfedae00fb5d631db476b5eba8c1d77aed75d7afabeafb5bba83ada3eb6bebbb7bdad76edd76bbdfd7f6ef76f7bead1db5dedbab5b2d = true := by decide +kernel

theorem closed : (searchMode 19301 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19301
