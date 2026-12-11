import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3301
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[20]? = some 3301 ∧
    ordinaryCells[20]? = some 0xeb80deb775dfeaffabd77dd75a8000e831dafd5d4df7ffd5db7f7ffd757477dda3b5debafbefb5deb5b7b7b7db7d01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a0eec6fb6d6beaed2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3301 0xeb80deb775dfeaffabd77dd75a8000e831dafd5d4df7ffd5db7f7ffd757477dda3b5debafbefb5deb5b7b7b7db7d01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a0eec6fb6d6beaed2b = true := by decide +kernel

theorem closed : (searchMode 3301 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3301
