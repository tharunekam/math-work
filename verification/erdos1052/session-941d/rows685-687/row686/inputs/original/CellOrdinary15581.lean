import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15581
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[475]? = some 15581 ∧
    ordinaryCells[475]? = some 0x780000da38f4049ed7df7fd40007580ec7adbbefffff7fdfff5d7daff6ea3f6b5dea03af7a3ff7bb75f6ba8dd7b7dfdef500018dd6eb476eb6befa83ad747afb46ebaebfeffbb5d474744f5fa03a3a26d13c7fffbfeffaeadd6ed04ffa000204f7fffdff6ffb75ffff7beebfbdaea36f6f7aeef7defaba83bd5db5eed1bedb5f56ed2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15581 0x780000da38f4049ed7df7fd40007580ec7adbbefffff7fdfff5d7daff6ea3f6b5dea03af7a3ff7bb75f6ba8dd7b7dfdef500018dd6eb476eb6befa83ad747afb46ebaebfeffbb5d474744f5fa03a3a26d13c7fffbfeffaeadd6ed04ffa000204f7fffdff6ffb75ffff7beebfbdaea36f6f7aeef7defaba83bd5db5eed1bedb5f56ed2e = true := by decide +kernel

theorem closed : (searchMode 15581 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15581
