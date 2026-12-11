import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11981
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[326]? = some 11981 ∧
    ordinaryCells[326]? = some 0x1e000ddbbaefafdd47daeb1b6ebabeba83b5faea3ad76d7d5da0027bfebfed75da3fed6ba8fab7b7bd777bef7d5a37db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11981 0x1e000ddbbaefafdd47daeb1b6ebabeba83b5faea3ad76d7d5da0027bfebfed75da3fed6ba8fab7b7bd777bef7d5a37db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 11981 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11981
