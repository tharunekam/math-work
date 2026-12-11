import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18457
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[587]? = some 18457 ∧
    ordinaryCells[587]? = some 0xdc00000181bb47dfbfabedadd41d5db577757ffdab5d7fd5db400000600c06eaf47deedf7fabaf6d751babbb7bd777bbdefaba80ebedb5f56ed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18457 0xdc00000181bb47dfbfabedadd41d5db577757ffdab5d7fd5db400000600c06eaf47deedf7fabaf6d751babbb7bd777bbdefaba80ebedb5f56ed2c = true := by decide +kernel

theorem closed : (searchMode 18457 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18457
