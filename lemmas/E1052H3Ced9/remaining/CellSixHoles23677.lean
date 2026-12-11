import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles23677
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[70]? = some 23677 ∧
    sixHolesCells[70]? = some 0xdc04c6fabda21c4df54ded7fffdaffb5aebfb401b7d07daeb6fa8341d5d5c6f7ed7fd757aeadbfeaeda03efb5f5a3ada375776f7aeef77bdf57501bedb5f56ed36 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 23677 0xdc04c6fabda21c4df54ded7fffdaffb5aebfb401b7d07daeb6fa8341d5d5c6f7ed7fd757aeadbfeaeda03efb5f5a3ada375776f7aeef77bdf57501bedb5f56ed36 = true := by decide +kernel

theorem closed : (searchMode 23677 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles23677
