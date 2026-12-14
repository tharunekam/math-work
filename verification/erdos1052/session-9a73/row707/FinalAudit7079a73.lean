import lemmas.E1052Session9a73.Row707.Final

/- Exact original row contracts. All three types are copied from the immutable
original header; no successful diagnostic substitutes for a compiled proof. -/

namespace E1052Session9a73.Row707Audit

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem exact_original_position : ordinaryRows[431]? = some 14489 ∧
    ordinaryCells[431]? = some 0x1eb7bbbebbaebea00ebad1e8fa375f51fd477d68faea306bdbf7bf7bf7bf553bdbfbdeaed7ab7fd56dd07efad075b44dfbfea3febda837efad7b6003407576b7aed1d1d6bed1bb7575dac7ebadfeffaeadd5bfeaed077afab4004efabed46dec01e37d47d7ffabd01bae8ebeaebd75ebd63ed75b5f5d76bbaf5bd5fdfedbbdf7aeef7edf7bdefbfd5a3d1badfb6fab5b39 := by
  simpa only [E1052Session9a73.Row707.cell] using E1052Session9a73.Row707.position

theorem exact_original_test : test .ordinary 14489 0x1eb7bbbebbaebea00ebad1e8fa375f51fd477d68faea306bdbf7bf7bf7bf553bdbfbdeaed7ab7fd56dd07efad075b44dfbfea3febda837efad7b6003407576b7aed1d1d6bed1bb7575dac7ebadfeffaeadd5bfeaed077afab4004efabed46dec01e37d47d7ffabd01bae8ebeaebd75ebd63ed75b5f5d76bbaf5bd5fdfedbbdf7aeef7edf7bdefbfd5a3d1badfb6fab5b39 = true := by
  simpa only [E1052Session9a73.Row707.cell] using E1052Session9a73.Row707.accepted

theorem exact_original_closure : (searchMode 14489 53 .ordinary).unresolved = 0 :=
  @E1052Session9a73.Row707.closed

end E1052Session9a73.Row707Audit

#print axioms E1052Session9a73.Row707.position
#print axioms E1052Session9a73.Row707.configuration_valid
#print axioms E1052Session9a73.Row707.base_positive
#print axioms E1052Session9a73.Row707.cutoff_gt_four
#print axioms E1052Session9a73.Row707.denominator_positive
#print axioms E1052Session9a73.Row707.initial_code
#print axioms E1052Session9a73.Row707.terminal_code
#print axioms E1052Session9a73.Row707.complete_frontier
#print axioms E1052Session9a73.Row707.residual_closed
#print axioms E1052Session9a73.Row707.accepted
#print axioms E1052Session9a73.Row707.closed
#print axioms E1052Session9a73.Row707Audit.exact_original_position
#print axioms E1052Session9a73.Row707Audit.exact_original_test
#print axioms E1052Session9a73.Row707Audit.exact_original_closure
