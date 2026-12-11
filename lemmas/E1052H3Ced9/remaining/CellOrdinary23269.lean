import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23269
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[780]? = some 23269 ∧
    ordinaryCells[780]? = some 0xf7b5f6b01f7d6b6bfdff576ebdbeaead0f47ad7fffdffff55b63da03dada36ffbd6bddbfed76dbfef5b7bd7bddbfedf63df77bead1f6af6bfedbab5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23269 0xf7b5f6b01f7d6b6bfdff576ebdbeaead0f47ad7fffdffff55b63da03dada36ffbd6bddbfed76dbfef5b7bd7bddbfedf63df77bead1f6af6bfedbab5b30 = true := by decide +kernel

theorem closed : (searchMode 23269 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23269
