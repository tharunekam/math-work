import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles12433
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[35]? = some 12433 ∧
    sixHolesCells[35]? = some 0x3c00001eac1fbfeaddbbf5afd5dbefed5d5b75afabefa8ed1b75d75aeec776ef5f7dabefaed6eef5d6f5f54001d747df7da35efbed06f5f507afaebd7aef5b6faffb56ebaf6bb68ffb775ff568dd5ddbdebbbddef7d5a37db6b5b3c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 12433 0x3c00001eac1fbfeaddbbf5afd5dbefed5d5b75afabefa8ed1b75d75aeec776ef5f7dabefaed6eef5d6f5f54001d747df7da35efbed06f5f507afaebd7aef5b6faffb56ebaf6bb68ffb775ff568dd5ddbdebbbddef7d5a37db6b5b3c = true := by decide +kernel

theorem closed : (searchMode 12433 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles12433
