import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles7873
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[27]? = some 7873 ∧
    sixHolesCells[27]? = some 0x1b80fabeafb47d7d5b76bffea036ef401f5badb7410faa1f57d5f6809b76f6ed0000100ef570706debd41ed75ef7ffeafffffffeebfa0ffefffabeba3ebd01b5debadd5d5803ed75b1e8dadb5d5bbfffeaeda003edd75d683ada027bfebfed76ac6eaeedef5ddeef7beaea0fed5ed1bedb5f56ed44 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 7873 0x1b80fabeafb47d7d5b76bffea036ef401f5badb7410faa1f57d5f6809b76f6ed0000100ef570706debd41ed75ef7ffeafffffffeebfa0ffefffabeba3ebd01b5debadd5d5803ed75b1e8dadb5d5bbfffeaeda003edd75d683ada027bfebfed76ac6eaeedef5ddeef7beaea0fed5ed1bedb5f56ed44 = true := by decide +kernel

theorem closed : (searchMode 7873 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles7873
