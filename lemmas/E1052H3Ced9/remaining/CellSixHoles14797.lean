import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles14797
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[44]? = some 14797 ∧
    sixHolesCells[44]? = some 0x1edebeb0001f5d77ebfd475ff56befa8038df5faebfeb476befa8fabb5daed757aebfdff501bfdff51d1d75a0ed75b1b01d5d75afb5feffaffb56eb75da3a3bd7d5a36f5efbd1daebdebdebbd7bef7fd8ebad757aefefbbfef568faef7ddbab5b3f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 14797 0x1edebeb0001f5d77ebfd475ff56befa8038df5faebfeb476befa8fabb5daed757aebfdff501bfdff51d1d75a0ed75b1b01d5d75afb5feffaffb56eb75da3a3bd7d5a36f5efbd1daebdebdebbd7bef7fd8ebad757aefefbbfef568faef7ddbab5b3f = true := by decide +kernel

theorem closed : (searchMode 14797 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles14797
