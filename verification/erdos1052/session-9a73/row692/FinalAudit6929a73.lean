import lemmas.E1052Session9a73.Row692.Final

/-! Exact original row contracts and recursive axiom audit.
Session sess-20261214-0600-9a73. No numerical proof is asserted by this audit
unless the full imported Final module and every segment have compiled. -/

namespace E1052Session9a73.Row692Audit

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem exact_original_position : sixHoleRows[54]? = some 17041 ∧
    sixHolesCells[54]? = some 0x1da3740010ed6dbaebad6d7d5f5001f6badba026eadd77ab6b6b6b6d756d8377add7beb475b46ebdfbf7af577603ddac07d68dbb5dd76bdd76bdf7df6f51db44c7d4777df6bedfd5add6eafff56d7abaa4d7d5aebf6bd5d5bea3ada3aed6bafbfd7bebdf57bd7adf6fbefaf5edde3eaf5aed1babbbdef7bd777fab40768faf6fb6fb7ab5b3b := by
  simpa only [E1052Session9a73.Row692.cell] using E1052Session9a73.Row692.position

theorem exact_original_test : test .sixHoles 17041 0x1da3740010ed6dbaebad6d7d5f5001f6badba026eadd77ab6b6b6b6d756d8377add7beb475b46ebdfbf7af577603ddac07d68dbb5dd76bdd76bdf7df6f51db44c7d4777df6bedfd5add6eafff56d7abaa4d7d5aebf6bd5d5bea3ada3aed6bafbfd7bebdf57bd7adf6fbefaf5edde3eaf5aed1babbbdef7bd777fab40768faf6fb6fb7ab5b3b = true := by
  simpa only [E1052Session9a73.Row692.cell] using E1052Session9a73.Row692.accepted

theorem exact_original_closure : (searchMode 17041 53 .sixHoles).unresolved = 0 :=
  @E1052Session9a73.Row692.closed

end E1052Session9a73.Row692Audit

#print axioms E1052Session9a73.Row692.position
#print axioms E1052Session9a73.Row692.configuration_valid
#print axioms E1052Session9a73.Row692.base_positive
#print axioms E1052Session9a73.Row692.cutoff_gt_four
#print axioms E1052Session9a73.Row692.denominator_positive
#print axioms E1052Session9a73.Row692.initial_code
#print axioms E1052Session9a73.Row692.terminal_code
#print axioms E1052Session9a73.Row692.complete_frontier
#print axioms E1052Session9a73.Row692.residual_closed
#print axioms E1052Session9a73.Row692.accepted
#print axioms E1052Session9a73.Row692.closed
#print axioms E1052Session9a73.Row692Audit.exact_original_position
#print axioms E1052Session9a73.Row692Audit.exact_original_test
#print axioms E1052Session9a73.Row692Audit.exact_original_closure
