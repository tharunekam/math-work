import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9461
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[233]? = some 9461 ∧
    ordinaryCells[233]? = some 0x7bdafb580fbeafb6b631baebaebabfed5b63b6eaed01d6d1b1d631fbeadbeaebb6dff683add6deed7d5d7b5ba0fd5f57df57bd7bddedbfedf63abbeef7d5a0f6baf7d5fedbab5b27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9461 0x7bdafb580fbeafb6b631baebaebabfed5b63b6eaed01d6d1b1d631fbeadbeaebb6dff683add6deed7d5d7b5ba0fd5f57df57bd7bddedbfedf63abbeef7d5a0f6baf7d5fedbab5b27 = true := by decide +kernel

theorem closed : (searchMode 9461 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9461
