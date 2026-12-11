import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6089
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[108]? = some 6089 ∧
    ordinaryCells[108]? = some 0x4f6d70001d58875756ef7dd7476bab7beaefbd68eac768dedf576bd5fdfeda00fb575ffefffabedefaba8c43c1bb5ffffff7fffffd51bebeaed076b68eb7b7bd77780eff57d5bed1ef5eb7dbbbdefab4637c7d5dadd7db1edb5d5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6089 0x4f6d70001d58875756ef7dd7476bab7beaefbd68eac768dedf576bd5fdfeda00fb575ffefffabedefaba8c43c1bb5ffffff7fffffd51bebeaed076b68eb7b7bd77780eff57d5bed1ef5eb7dbbbdefab4637c7d5dadd7db1edb5d5b29 = true := by decide +kernel

theorem closed : (searchMode 6089 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6089
