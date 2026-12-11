import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3229
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[19]? = some 3229 ∧
    ordinaryCells[19]? = some 0x1e003aff7fd41e80df57df5efaf7d5f560875f477afad7fffdffff55baf5f57683b5b476babdbdebbbddef7d5a37db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3229 0x1e003aff7fd41e80df57df5efaf7d5f560875f477afad7fffdffff55baf5f57683b5b476babdbdebbbddef7d5a37db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 3229 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3229
