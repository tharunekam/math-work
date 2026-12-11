import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16273
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[500]? = some 16273 ∧
    ordinaryCells[500]? = some 0x9e3ed76d75bab6db76afad76b01f5baed1f6dadbfed6fbd475d6fdabfeb76bdbb0076eb75d5fd5c1ddbad75fdfd5d7583d7aebeb5fafb756fafabb4013e80e3e3ef80e3bb7fffd5d6d1d6bdbdebbbc7d5d7fded7d6b6f6f6f7bbdefab463af6bedbb6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16273 0x9e3ed76d75bab6db76afad76b01f5baed1f6dadbfed6fbd475d6fdabfeb76bdbb0076eb75d5fd5c1ddbad75fdfd5d7583d7aebeb5fafb756fafabb4013e80e3e3ef80e3bb7fffd5d6d1d6bdbdebbbc7d5d7fded7d6b6f6f6f7bbdefab463af6bedbb6b5b30 = true := by decide +kernel

theorem closed : (searchMode 16273 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16273
