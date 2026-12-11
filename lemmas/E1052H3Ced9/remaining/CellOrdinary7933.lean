import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7933
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[176]? = some 7933 ∧
    ordinaryCells[176]? = some 0x3ed707eaf51d77abd4dbe363ef577fabeb136ef576def6f6dff6a03feffabed6c6e8376bb5eb53adaffffb56dbfffeabaed7b401f7da0ed7583b5d75ebd1a3ada36ebdda77beaeedef5ef76ffb775efbbdf5756ed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7933 0x3ed707eaf51d77abd4dbe363ef577fabeb136ef576def6f6dff6a03feffabed6c6e8376bb5eb53adaffffb56dbfffeabaed7b401f7da0ed7583b5d75ebd1a3ada36ebdda77beaeedef5ef76ffb775efbbdf5756ed2f = true := by decide +kernel

theorem closed : (searchMode 7933 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7933
