import lemmas.E1052Session9a73.Row711.Final

/- Exact original row contracts. All three types are copied from the immutable
original header; no successful diagnostic substitutes for a compiled proof. -/

namespace E1052Session9a73.Row711Audit

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem exact_original_position : ordinaryRows[198]? = some 8573 ∧
    ordinaryCells[198]? = some 0x7bddafb5803ed75838fab5bac7d6bd6831baeb5d5f57d5b401f55aebbb506b746b75afadd5d6bd6ebbb5bfd6b6dbbb5f5077beafb6d7680368ffbfed5d6d1f5efab407af5faff57dbaff56ebd6bb5ddadbfed0018eafbd5d6fad7adebedf6d01ff5eae80fd7fd47db5ff5aeb7577bebbeaf7aeedeef6ebfedf60fd6b75ddb5df77bead075768ef41bab7daf57afdf5bab5b30 := by
  simpa only [E1052Session9a73.Row711.cell] using E1052Session9a73.Row711.position

theorem exact_original_test : test .ordinary 8573 0x7bddafb5803ed75838fab5bac7d6bd6831baeb5d5f57d5b401f55aebbb506b746b75afadd5d6bd6ebbb5bfd6b6dbbb5f5077beafb6d7680368ffbfed5d6d1f5efab407af5faff57dbaff56ebd6bb5ddadbfed0018eafbd5d6fad7adebedf6d01ff5eae80fd7fd47db5ff5aeb7577bebbeaf7aeedeef6ebfedf60fd6b75ddb5df77bead075768ef41bab7daf57afdf5bab5b30 = true := by
  simpa only [E1052Session9a73.Row711.cell] using E1052Session9a73.Row711.accepted

theorem exact_original_closure : (searchMode 8573 53 .ordinary).unresolved = 0 :=
  @E1052Session9a73.Row711.closed

end E1052Session9a73.Row711Audit

#print axioms E1052Session9a73.Row711.position
#print axioms E1052Session9a73.Row711.configuration_valid
#print axioms E1052Session9a73.Row711.base_positive
#print axioms E1052Session9a73.Row711.cutoff_gt_four
#print axioms E1052Session9a73.Row711.denominator_positive
#print axioms E1052Session9a73.Row711.initial_code
#print axioms E1052Session9a73.Row711.terminal_code
#print axioms E1052Session9a73.Row711.complete_frontier
#print axioms E1052Session9a73.Row711.residual_closed
#print axioms E1052Session9a73.Row711.accepted
#print axioms E1052Session9a73.Row711.closed
#print axioms E1052Session9a73.Row711Audit.exact_original_position
#print axioms E1052Session9a73.Row711Audit.exact_original_test
#print axioms E1052Session9a73.Row711Audit.exact_original_closure
