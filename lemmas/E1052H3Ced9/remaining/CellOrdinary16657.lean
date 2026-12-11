import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16657
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[516]? = some 16657 ∧
    ordinaryCells[516]? = some 0x370001defabedadbfead006e80daeb7fd5add5ff6ad83a8d6badd6d60c636beaeb7effabb6d001d6d1bb5776eef5ddeef7bead1d7db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16657 0x370001defabedadbfead006e80daeb7fd5add5ff6ad83a8d6badd6d60c636beaeb7effabb6d001d6d1bb5776eef5ddeef7bead1d7db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 16657 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16657
