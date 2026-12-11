import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5437
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[86]? = some 5437 ∧
    ordinaryCells[86]? = some 0x1e000031ba0efab1debdf7f51fdfd5f6b68843e83ea6d493d7ffdab75bb401daed7e80fbddae80e3bb7fc777bddfeffaeff7fdff5ebaffbfeed751b7b7bd777bef7d5a37db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5437 0x1e000031ba0efab1debdf7f51fdfd5f6b68843e83ea6d493d7ffdab75bb401daed7e80fbddae80e3bb7fc777bddfeffaeff7fdff5ebaffbfeed751b7b7bd777bef7d5a37db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 5437 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5437
