import lemmas.E1052Session9a73.Row716.Final

/- Exact original row contracts. All three types are copied from the immutable
original header; no successful diagnostic substitutes for a compiled proof. -/

namespace E1052Session9a73.Row716Audit

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem exact_original_position : ordinaryRows[654]? = some 20149 ∧
    ordinaryCells[654]? = some 0x3ded7dac0007d01d776f7adef50776c6baef7df504ddafaf7b5f7d7db5f575007f5e8f5ebabfeffbfed5d5d6376800e8306fad6d6ddbbd6dddaeb600ea3a35d77f8d777bdd6ff7fd5fdfd5ff7fd6ba8d80003b5da00df51bb5d06f477abeb1bd7d6fadbeb7faffbd5a0063dafabbd7bebdf5f7bed7d6bdadeedff68ef58ea3ddb5baf7af7bb7fdbec7beef7d5a3ed75fedbab5b30 := by
  simpa only [E1052Session9a73.Row716.cell] using E1052Session9a73.Row716.position

theorem exact_original_test : test .ordinary 20149 0x3ded7dac0007d01d776f7adef50776c6baef7df504ddafaf7b5f7d7db5f575007f5e8f5ebabfeffbfed5d5d6376800e8306fad6d6ddbbd6dddaeb600ea3a35d77f8d777bdd6ff7fd5fdfd5ff7fd6ba8d80003b5da00df51bb5d06f477abeb1bd7d6fadbeb7faffbd5a0063dafabbd7bebdf5f7bed7d6bdadeedff68ef58ea3ddb5baf7af7bb7fdbec7beef7d5a3ed75fedbab5b30 = true := by
  simpa only [E1052Session9a73.Row716.cell] using E1052Session9a73.Row716.accepted

theorem exact_original_closure : (searchMode 20149 53 .ordinary).unresolved = 0 :=
  @E1052Session9a73.Row716.closed

end E1052Session9a73.Row716Audit

#print axioms E1052Session9a73.Row716.position
#print axioms E1052Session9a73.Row716.configuration_valid
#print axioms E1052Session9a73.Row716.base_positive
#print axioms E1052Session9a73.Row716.cutoff_gt_four
#print axioms E1052Session9a73.Row716.denominator_positive
#print axioms E1052Session9a73.Row716.initial_code
#print axioms E1052Session9a73.Row716.terminal_code
#print axioms E1052Session9a73.Row716.complete_frontier
#print axioms E1052Session9a73.Row716.residual_closed
#print axioms E1052Session9a73.Row716.accepted
#print axioms E1052Session9a73.Row716.closed
#print axioms E1052Session9a73.Row716Audit.exact_original_position
#print axioms E1052Session9a73.Row716Audit.exact_original_test
#print axioms E1052Session9a73.Row716Audit.exact_original_closure
