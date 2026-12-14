import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles3253
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[6]? = some 3253 ∧
    sixHolesCells[6]? = some 0x780d83ab7df6fdf6fabefa8ed1b75ddbefbeb58c60ddf47adbd7da800e8eddb46c76eda3b7bea000c6d1d6ddc6dddf501db41d1d75efebda8ebaed5defbedf41bdf7dbe8ed76bed1daed7dbb776eebfed5baebdaeda0ebaf5effbfedff7bafef568dd5ddbdebbbddef7d5a37db6b5b3c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 3253 0x780d83ab7df6fdf6fabefa8ed1b75ddbefbeb58c60ddf47adbd7da800e8eddb46c76eda3b7bea000c6d1d6ddc6dddf501db41d1d75efebda8ebaed5defbedf41bdf7dbe8ed76bed1daed7dbb776eebfed5baebdaeda0ebaf5effbfedff7bafef568dd5ddbdebbbddef7d5a37db6b5b3c = true := by decide +kernel

theorem closed : (searchMode 3253 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles3253
