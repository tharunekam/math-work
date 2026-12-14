import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

open WitegForest WitegNumericInstructions WitegRejectedCover H3ResidualF2f3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[32]? = some 10321 ∧
    sixHolesCells[32]? = some cell := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem configuration_valid : (makeConfig 10321 53 .sixHoles).valid = true := by
  decide +kernel

theorem base_positive : 0 < (10321 : Nat) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem cutoff_gt_four : 4 < cut := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem denominator_positive : 0 < (makeConfig 10321 53 .sixHoles).tailCap.den := by
  decide +kernel

theorem initial_code : codeAt 0 = initialCode := by
  simp only [codeAt, Nat.pow_zero, Nat.div_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem terminal_code : codeAt 3837 = 0 := by decide +kernel

end E1052Session9a73.Row841

#print axioms E1052Session9a73.Row841.position
#print axioms E1052Session9a73.Row841.configuration_valid
#print axioms E1052Session9a73.Row841.base_positive
#print axioms E1052Session9a73.Row841.cutoff_gt_four
#print axioms E1052Session9a73.Row841.denominator_positive
#print axioms E1052Session9a73.Row841.initial_code
#print axioms E1052Session9a73.Row841.terminal_code
