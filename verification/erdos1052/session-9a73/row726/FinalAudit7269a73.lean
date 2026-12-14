import lemmas.E1052Session9a73.Row726.Final

/- Exact original row contracts. All three types are copied from the immutable
original header; no successful diagnostic substitutes for a compiled proof. -/

namespace E1052Session9a73.Row726Audit

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem exact_original_position : ordinaryRows[518]? = some 16693 ∧
    ordinaryCells[518]? = some 0x31bb6803eb7b41ddfabeafafbfaea271da3b5ddb6b4d68dadbab6f6ad001f5ae83bbebd4757d5efbea376dd7df560eafb6af5d75efb7fdff756dbb47df56d1b7b007d7d5bbaed075dd5e9ead6d6fa8efad76f7f5001fb5a37dfd5077abb1c1dbf7ed7dff5775ddf7f5fd6fffbdbdebbbc7add5ed013dbda3ead13afdef56bb77ef7d47afbfafeddfead01803a27b756db6deadddb6fb6fb7ab5b2d := by
  simpa only [E1052Session9a73.Row726.cell] using E1052Session9a73.Row726.position

theorem exact_original_test : test .ordinary 16693 0x31bb6803eb7b41ddfabeafafbfaea271da3b5ddb6b4d68dadbab6f6ad001f5ae83bbebd4757d5efbea376dd7df560eafb6af5d75efb7fdff756dbb47df56d1b7b007d7d5bbaed075dd5e9ead6d6fa8efad76f7f5001fb5a37dfd5077abb1c1dbf7ed7dff5775ddf7f5fd6fffbdbdebbbc7add5ed013dbda3ead13afdef56bb77ef7d47afbfafeddfead01803a27b756db6deadddb6fb6fb7ab5b2d = true := by
  simpa only [E1052Session9a73.Row726.cell] using E1052Session9a73.Row726.accepted

theorem exact_original_closure : (searchMode 16693 53 .ordinary).unresolved = 0 :=
  @E1052Session9a73.Row726.closed

end E1052Session9a73.Row726Audit

#print axioms E1052Session9a73.Row726.position
#print axioms E1052Session9a73.Row726.configuration_valid
#print axioms E1052Session9a73.Row726.base_positive
#print axioms E1052Session9a73.Row726.cutoff_gt_four
#print axioms E1052Session9a73.Row726.denominator_positive
#print axioms E1052Session9a73.Row726.initial_code
#print axioms E1052Session9a73.Row726.terminal_code
#print axioms E1052Session9a73.Row726.complete_frontier
#print axioms E1052Session9a73.Row726.residual_closed
#print axioms E1052Session9a73.Row726.accepted
#print axioms E1052Session9a73.Row726.closed
#print axioms E1052Session9a73.Row726Audit.exact_original_position
#print axioms E1052Session9a73.Row726Audit.exact_original_test
#print axioms E1052Session9a73.Row726Audit.exact_original_closure
