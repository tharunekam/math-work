import lemmas.E1052SessionA4gm.Row709.Accepted

/-!
# Independent literal contracts for original packet row709

Prepared by sess-20261214-0603-a4gm. These contract sources are not evidence
of successful compilation; the independent receipt records that gate.
The unchanged original certificate is written in full in both statements.
No candidate cell alias, inferred type or replacement test defines a goal.
-/

namespace E1052SessionA4gm.Row709.ExpectedTypes

theorem literal_position :
    WitegRejectedCover.ordinaryRows[289]? = some 10993 ∧
    WitegNumericInstructions.ordinaryCells[289]? = some
      0x27f5af5b80ee8efb6d7800307dab7d5f7aba8ed5dd6eeef7f6d00001f5b5f7efea03ed075fdfd46ed7f6d7a8030183838f75d7d1ebbb41c6b59f56bf77ffafffb57abb7707beb5d75db76ebfeadd7d5da000e8fbeab1d6027bfebfedd77a034f5027bfebfedd5ef7d5ed47df7b7ad75776f7aeef07bda0f577689d6bb5bb5ed6dfdedf6ef7bead18f6d75ed6fb6edaeadd2f :=
  E1052SessionA4gm.Row709.position

theorem literal_original_acceptance :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 10993
      0x27f5af5b80ee8efb6d7800307dab7d5f7aba8ed5dd6eeef7f6d00001f5b5f7efea03ed075fdfd46ed7f6d7a8030183838f75d7d1ebbb41c6b59f56bf77ffafffb57abb7707beb5d75db76ebfeadd7d5da000e8fbeab1d6027bfebfedd77a034f5027bfebfedd5ef7d5ed47df7b7ad75776f7aeef07bda0f577689d6bb5bb5ed6dfdedf6ef7bead18f6d75ed6fb6edaeadd2f = true :=
  E1052SessionA4gm.Row709.accepted

theorem literal_semantic_closure :
    (WitegForest.searchMode 10993 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionA4gm.Row709.closed

end E1052SessionA4gm.Row709.ExpectedTypes

#print axioms E1052SessionA4gm.Row709.position
#print axioms E1052SessionA4gm.Row709.accepted
#print axioms E1052SessionA4gm.Row709.closed
#print axioms E1052SessionA4gm.Row709.ExpectedTypes.literal_position
#print axioms E1052SessionA4gm.Row709.ExpectedTypes.literal_original_acceptance
#print axioms E1052SessionA4gm.Row709.ExpectedTypes.literal_semantic_closure
