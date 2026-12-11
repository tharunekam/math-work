import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19417
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[621]? = some 19417 ∧
    ordinaryCells[621]? = some 0x1ef6bed600003daf5badddd1f7d5f6d6ea0cdbbabfed5aeb1db5da003ef76badddef7fd5d7b6ba8d83800ebdf7dbea3ad63adddadd5b5da9efbed7d5f56df575ddbfed075ddaebda0c6ed1dad75f5beafb5ef5ef77b6ffb7d8eaefbbdf57da803dafbeaff6dd5f56ed35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19417 0x1ef6bed600003daf5badddd1f7d5f6d6ea0cdbbabfed5aeb1db5da003ef76badddef7fd5d7b6ba8d83800ebdf7dbea3ad63adddadd5b5da9efbed7d5f56df575ddbfed075ddaebda0c6ed1dad75f5beafb5ef5ef77b6ffb7d8eaefbbdf57da803dafbeaff6dd5f56ed35 = true := by decide +kernel

theorem closed : (searchMode 19417 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19417
