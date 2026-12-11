import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4933
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[71]? = some 4933 ∧
    ordinaryCells[71]? = some 0x370000001dbbea0fb5daeb75001fda8fedf5758ddebadeb5ff6add7fd5db40007fd013dff5ff6ba00031f56da04de80e8dd753aebd7bfffe8ffff7fffd7fffdaf7bb5d46eaeedef5ddeef7bead1d7db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4933 0x370000001dbbea0fb5daeb75001fda8fedf5758ddebadeb5ff6add7fd5db40007fd013dff5ff6ba00031f56da04de80e8dd753aebd7bfffe8ffff7fffd7fffdaf7bb5d46eaeedef5ddeef7bead1d7db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 4933 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4933
