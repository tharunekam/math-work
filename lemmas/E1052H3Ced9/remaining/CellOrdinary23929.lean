import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23929
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[810]? = some 23929 ∧
    ordinaryCells[810]? = some 0x7bdafb580003bebddeafbfaa3a3afbfeaf400075a3affabbdfda00efa83efabadbd5ebab6ffa8f6800ffaafb57ad1d6d1babfeffdfad7bb7fdaebaebfeb7fdfeb6f7af7bb7fdbec7beef7d5ff6a00f7ed5ed75fedbabef56ed29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23929 0x7bdafb580003bebddeafbfaa3a3afbfeaf400075a3affabbdfda00efa83efabadbd5ebab6ffa8f6800ffaafb57ad1d6d1babfeffdfad7bb7fdaebaebfeb7fdfeb6f7af7bb7fdbec7beef7d5ff6a00f7ed5ed75fedbabef56ed29 = true := by decide +kernel

theorem closed : (searchMode 23929 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23929
