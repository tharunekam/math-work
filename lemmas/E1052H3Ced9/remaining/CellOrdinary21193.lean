import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21193
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[697]? = some 21193 ∧
    ordinaryCells[697]? = some 0x1e0003ad1d8edebdfdf68375ebaef75f51d680f6af5ffff7fffdd46d1db5ff576d01f6b7fffdead07d5bdbdebbbddef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21193 0x1e0003ad1d8edebdfdf68375ebaef75f51d680f6af5ffff7fffdd46d1db5ff576d01f6b7fffdead07d5bdbdebbbddef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 21193 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21193
