import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles19553
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[59]? = some 19553 ∧
    sixHolesCells[59]? = some 0x1e03bdf57defaeadeaf501d6b7a03aeb5bd7df55ff7fd56badda3a03abfeffaeaed1fb475ebed5baf475dadf5d1badf5d763aed6faebb76d07ad7dafb6fb6efb6eedff56f51b7b7bd777bef7d5a37db6b5b3c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 19553 0x1e03bdf57defaeadeaf501d6b7a03aeb5bd7df55ff7fd56badda3a03abfeffaeaed1fb475ebed5baf475dadf5d1badf5d763aed6faebb76d07ad7dafb6fb6efb6eedff56f51b7b7bd777bef7d5a37db6b5b3c = true := by decide +kernel

theorem closed : (searchMode 19553 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles19553
