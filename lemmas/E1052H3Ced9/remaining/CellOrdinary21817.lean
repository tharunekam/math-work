import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21817
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[725]? = some 21817 ∧
    ordinaryCells[725]? = some 0x1bbbdf57a00003ead803efabedad8e3775dd757fdab1badfffeaffadb40000757ea3afafb5efabbb47d7daf7d5daf6befb5075b41babbb7bd777bbdefaba80ebedb5f56ed2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21817 0x1bbbdf57a00003ead803efabedad8e3775dd757fdab1badfffeaffadb40000757ea3afafb5efabbb47d7daf7d5daf6befb5075b41babbb7bd777bbdefaba80ebedb5f56ed2e = true := by decide +kernel

theorem closed : (searchMode 21817 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21817
