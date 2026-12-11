import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10753
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[280]? = some 10753 ∧
    ordinaryCells[280]? = some 0x7f6d701d7daebad6ebd1bdf5d5bac63eaf5bbb4747fbfffebab7a8c07b47a3aedef7ab5dbb7aeb777bfafeddeedef7d5a3b6bedbab5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10753 0x7f6d701d7daebad6ebd1bdf5d5bac63eaf5bbb4747fbfffebab7a8c07b47a3aedef7ab5dbb7aeb777bfafeddeedef7d5a3b6bedbab5b2b = true := by decide +kernel

theorem closed : (searchMode 10753 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10753
