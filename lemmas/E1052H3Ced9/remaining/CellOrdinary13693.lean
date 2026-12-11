import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13693
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[402]? = some 13693 ∧
    ordinaryCells[402]? = some 0x3b5c01f7d7751f7d5dad803d63abaeb5d5b7afabeaeaeed075b4768df013ba04f7b77f6adfed7fd5d5dbb758ff7d5befebfb77bb7bdf568ed7db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13693 0x3b5c01f7d7751f7d5dad803d63abaeb5d5b7afabeaeaeed075b4768df013ba04f7b77f6adfed7fd5d5dbb758ff7d5befebfb77bb7bdf568ed7db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 13693 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13693
