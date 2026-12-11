import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4273
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[49]? = some 4273 ∧
    ordinaryCells[49]? = some 0x7bdafb58003fd7d47f7f576b750757fdb575d6bffed5d5d63adda003a8000300068d83a8ddb76dcddb76dfa8ed75ebd7fd5d1d077b6aed76be837d5d75fb7edfc37aebf6fdbffd7fffffffd5ef5d7df546c40dbed5add6bddbfed1daf41df7dd5b5fad7d5ac75eb76bdebdeef6ebfedf63df77beafb5007b5dbfdf5babeaeaed31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4273 0x7bdafb58003fd7d47f7f576b750757fdb575d6bffed5d5d63adda003a8000300068d83a8ddb76dcddb76dfa8ed75ebd7fd5d1d077b6aed76be837d5d75fb7edfc37aebf6fdbffd7fffffffd5ef5d7df546c40dbed5add6bddbfed1daf41df7dd5b5fad7d5ac75eb76bdebdeef6ebfedf63df77beafb5007b5dbfdf5babeaeaed31 = true := by decide +kernel

theorem closed : (searchMode 4273 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4273
