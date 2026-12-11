import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18313
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[579]? = some 18313 ∧
    ordinaryCells[579]? = some 0x3c001f401fab5f571f5fdf68ec76b5bdbaffbd46dd74768dadd6800d80dd75affffbfffeea3fed6b5dafaf7d5db41ffff7fffdffff7abfffef6b68fababdbdebbbddef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18313 0x3c001f401fab5f571f5fdf68ec76b5bdbaffbd46dd74768dadd6800d80dd75affffbfffeea3fed6b5dafaf7d5db41ffff7fffdffff7abfffef6b68fababdbdebbbddef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 18313 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18313
