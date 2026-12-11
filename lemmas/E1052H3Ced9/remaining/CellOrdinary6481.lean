import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6481
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[125]? = some 6481 ∧
    ordinaryCells[125]? = some 0x1b803bea0edd47aeb5f6baed6dd7affbfebab6ffabb4075b60debbebefb5768eb68dd5ddbdebbbddef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6481 0x1b803bea0edd47aeb5f6baed6dd7affbfebab6ffabb4075b60debbebefb5768eb68dd5ddbdebbbddef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 6481 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6481
