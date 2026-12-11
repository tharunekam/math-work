import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12101
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[332]? = some 12101 ∧
    ordinaryCells[332]? = some 0x3ed7dac077beafb756dc01dfd0077f5fdabfed5b63da03ada36ebddbfed007a3ddc6efbfaefdfdfdbbf7f7f6fabfebebaebbb7bd7bddbfedf63df77bead1f6bfedbab5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12101 0x3ed7dac077beafb756dc01dfd0077f5fdabfed5b63da03ada36ebddbfed007a3ddc6efbfaefdfdfdbbf7f7f6fabfebebaebbb7bd7bddbfedf63df77bead1f6bfedbab5b2c = true := by decide +kernel

theorem closed : (searchMode 12101 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12101
