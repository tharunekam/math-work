import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5189
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[81]? = some 5189 ∧
    ordinaryCells[81]? = some 0x2001fa8f51dbd76e803b7d476f7e00ebb477dfbebdffd400000006eea74007efebab6bbdf7fd41eba3a31f5d8f7efbaeadc07d5b8eeda3dbabb41da3dafab71ddb476dd5daf7fdffbff7adf5bef5fda800fb5d6c1d75ebab77d5ebeaed075b476d757b7bd77783eafabdb5ebfbfdb7dbbdefab46ffb5afb6edaeadd2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5189 0x2001fa8f51dbd76e803b7d476f7e00ebb477dfbebdffd400000006eea74007efebab6bbdf7fd41eba3a31f5d8f7efbaeadc07d5b8eeda3dbabb41da3dafab71ddb476dd5daf7fdffbff7adf5bef5fda800fb5d6c1d75ebab77d5ebeaed075b476d757b7bd77783eafabdb5ebfbfdb7dbbdefab46ffb5afb6edaeadd2f = true := by decide +kernel

theorem closed : (searchMode 5189 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5189
