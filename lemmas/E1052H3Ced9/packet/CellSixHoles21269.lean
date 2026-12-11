import PureNumericDefault

/-! Exact inherited H3 row; certificate and original table positions are unchanged. -/
namespace E1052H3Ced9.SixHoles21269
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[63]? = some 21269 ∧
    sixHolesCells[63]? = some 0xeb803efabac603d75d7dabed58dd75aea37d1bad76eebeaedb41d6d1daed5ddbbb7aeef77bdf568ed7db6b5b38 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 21269 0xeb803efabac603d75d7dabed58dd75aea37d1bad76eebeaedb41d6d1daed5ddbbb7aeef77bdf568ed7db6b5b38 = true := by decide +kernel

theorem closed : (searchMode 21269 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.SixHoles21269
