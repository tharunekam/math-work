import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18229
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[575]? = some 18229 ∧
    ordinaryCells[575]? = some 0x1e0003ad07bea3ed75ba000df51beb7757507eba80fa34de831b6ead7db6beaed006fe027bfebd407475d63fdff575edaea3bd5af6f7aeef77bdf57501bedb5f56ed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18229 0x1e0003ad07bea3ed75ba000df51beb7757507eba80fa34de831b6ead7db6beaed006fe027bfebd407475d63fdff575edaea3bd5af6f7aeef77bdf57501bedb5f56ed2c = true := by decide +kernel

theorem closed : (searchMode 18229 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18229
