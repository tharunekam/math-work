import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11149
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[294]? = some 11149 ∧
    ordinaryCells[294]? = some 0x780ebfdff57df5edf5757d50fb57d07afad7fffdffff55f575bb41ffff7fffdbd5dadf51b7b7bd777bef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11149 0x780ebfdff57df5edf5757d50fb57d07afad7fffdffff55f575bb41ffff7fffdbd5dadf51b7b7bd777bef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 11149 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11149
