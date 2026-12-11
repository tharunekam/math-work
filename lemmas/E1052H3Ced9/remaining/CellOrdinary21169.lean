import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21169
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[696]? = some 21169 ∧
    ordinaryCells[696]? = some 0x3c075ea0fb506eed6003b75f6bafb68009bac75badf575dd76b7b5fbaba3d77dfab46ebd1ebdeeffaea3b5da0f1fd5bbead1f6d7fd5db400018d37af7aaeb683ef56bdbdebbbddef7d5ff6a037db6bef56ed32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21169 0x3c075ea0fb506eed6003b75f6bafb68009bac75badf575dd76b7b5fbaba3d77dfab46ebd1ebdeeffaea3b5da0f1fd5bbead1f6d7fd5db400018d37af7aaeb683ef56bdbdebbbddef7d5ff6a037db6bef56ed32 = true := by decide +kernel

theorem closed : (searchMode 21169 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21169
