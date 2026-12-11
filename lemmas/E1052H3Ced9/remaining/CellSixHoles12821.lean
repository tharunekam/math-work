import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles12821
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[36]? = some 12821 ∧
    sixHolesCells[36]? = some 0x7837075defeda000c07b6dddf501baed756df753d75d75f6b68edb1b6d1dbd1d775d5d77f75effafabaeb7683aeba36f6f7aeef7defaba89bedb5f56ed36 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 12821 0x7837075defeda000c07b6dddf501baed756df753d75d75f6b68edb1b6d1dbd1d775d5d77f75effafabaeb7683aeba36f6f7aeef7defaba89bedb5f56ed36 = true := by decide +kernel

theorem closed : (searchMode 12821 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles12821
