import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15913
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[488]? = some 15913 ∧
    ordinaryCells[488]? = some 0x3b5c01f6badd63adaf5d46faffffabfdf575f5f6bbb683ada3a3bbde3dfbf7affb5aeeddedbbefebfb77bb7bdf568ed7db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15913 0x3b5c01f6badd63adaf5d46faffffabfdf575f5f6bbb683ada3a3bbde3dfbf7affb5aeeddedbbefebfb77bb7bdf568ed7db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 15913 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15913
