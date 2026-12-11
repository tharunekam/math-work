import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21341
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[702]? = some 21341 ∧
    ordinaryCells[702]? = some 0x40feb5a0fd5f575b80fbf6b6dac76fbf6b6dbdfdb407df576b6fb75b757fdab6dda3ada36f6f7aeef07bd5bda3aeb5fdfedbedf7bead1bf6dbadaeadd2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21341 0x40feb5a0fd5f575b80fbf6b6dac76fbf6b6dbdfdb407df576b6fb75b757fdab6dda3ada36f6f7aeef07bd5bda3aeb5fdfedbedf7bead1bf6dbadaeadd2b = true := by decide +kernel

theorem closed : (searchMode 21341 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21341
