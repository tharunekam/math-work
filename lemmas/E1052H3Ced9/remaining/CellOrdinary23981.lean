import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23981
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[813]? = some 23981 ∧
    ordinaryCells[813]? = some 0x768fdfa834eeeb7abefeb5c0121daea1dadfd5b77ff7f7ffdb401db476eda3bdf57df51d1baebedadd7dad7a3bdf5db8dbbb77faeadb75dda3feddd7d5a31defbf7dbfab1c43bdf56d7fd5aeddbadeb7dfd7f6ef00493689b5bef6803aedfd7f5fd5fff7ffedbeddbdefab476d76d6fbeaf5b7b506dbed75b5f6c1bd75b5d5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23981 0x768fdfa834eeeb7abefeb5c0121daea1dadfd5b77ff7f7ffdb401db476eda3bdf57df51d1baebedadd7dad7a3bdf5db8dbbb77faeadb75dda3feddd7d5a31defbf7dbfab1c43bdf56d7fd5aeddbadeb7dfd7f6ef00493689b5bef6803aedfd7f5fd5fff7ffedbeddbdefab476d76d6fbeaf5b7b506dbed75b5f6c1bd75b5d5b30 = true := by decide +kernel

theorem closed : (searchMode 23981 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23981
