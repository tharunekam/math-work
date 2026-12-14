import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21997
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[734]? = some 21997 ∧
    ordinaryCells[734]? = some 0x3ded7dac0000077fab475b75d68f5bdb7dbf56eed0746eaeb7df68fbeaed6ea009baed75db5da00ffffb576bed757ded6dd1d6ebabfed5bac7b4001f68375f6b63db7bdfdefbaffaac068fab75dfebbfdff6baed751b7deb5eedff6bf5bef5b7bd7bddbfedf63df77bead1daf6bfedbab5b37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21997 0x3ded7dac0000077fab475b75d68f5bdb7dbf56eed0746eaeb7df68fbeaed6ea009baed75db5da00ffffb576bed757ded6dd1d6ebabfed5bac7b4001f68375f6b63db7bdfdefbaffaac068fab75dfebbfdff6baed751b7deb5eedff6bf5bef5b7bd7bddbfedf63df77bead1daf6bfedbab5b37 = true := by decide +kernel

theorem closed : (searchMode 21997 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21997
