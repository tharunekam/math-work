import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15013
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[450]? = some 15013 ∧
    ordinaryCells[450]? = some 0x26e3ac6fa8036eb6deb6f40747463af5fad7bd7adf6803d6ff7d5afad7f7f576bac7475f5b5f5f5afb7ffdab6dda3ada36f6f7aeef1db77fabbb7bd777bef7d5a31d63eaed75ed7db7db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15013 0x26e3ac6fa8036eb6deb6f40747463af5fad7bd7adf6803d6ff7d5afad7f7f576bac7475f5b5f5f5afb7ffdab6dda3ada36f6f7aeef1db77fabbb7bd777bef7d5a31d63eaed75ed7db7db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 15013 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15013
