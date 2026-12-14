import lemmas.E1052SessionA4gm.Row730.Accepted

/-!
# Independent literal contracts for original packet row730

Prepared by sess-20261214-0603-a4gm. These contract sources are not evidence
of successful compilation; the independent receipt records that gate.
The unchanged original certificate is written in full in both statements.
No candidate cell alias, inferred type or replacement test defines a goal.
-/

namespace E1052SessionA4gm.Row730.ExpectedTypes

theorem literal_position :
    WitegRejectedCover.ordinaryRows[283]? = some 10853 ∧
    WitegNumericInstructions.ordinaryCells[283]? = some
      0x1ffdffd6ebffefeb75d5ef68df6beda0e3db6bd000075d76aed1b58df7ed7dabda03ed75b7ebab6c7b4075b46df7ad7bb7fdac1efa8d001f50183abbadfbd5a3aeb76df5d0180dd7ab6ebefbafb5f68383df57763adb6faebd7debed7dbbb7aeefbdfdafbd5ff6ac768ddea3dbed777b7bddbfedfadf7adbdebdeedff6fb7680f6bdbebed5efba7beef7bdf77fabed4001b5ed1baffb7fdb7fdbd5deaeaed30 :=
  E1052SessionA4gm.Row730.position

theorem literal_original_acceptance :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 10853
      0x1ffdffd6ebffefeb75d5ef68df6beda0e3db6bd000075d76aed1b58df7ed7dabda03ed75b7ebab6c7b4075b46df7ad7bb7fdac1efa8d001f50183abbadfbd5a3aeb76df5d0180dd7ab6ebefbafb5f68383df57763adb6faebd7debed7dbbb7aeefbdfdafbd5ff6ac768ddea3dbed777b7bddbfedfadf7adbdebdeedff6fb7680f6bdbebed5efba7beef7bdf77fabed4001b5ed1baffb7fdb7fdbd5deaeaed30 = true :=
  E1052SessionA4gm.Row730.accepted

theorem literal_semantic_closure :
    (WitegForest.searchMode 10853 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionA4gm.Row730.closed

end E1052SessionA4gm.Row730.ExpectedTypes

#print axioms E1052SessionA4gm.Row730.position
#print axioms E1052SessionA4gm.Row730.accepted
#print axioms E1052SessionA4gm.Row730.closed
#print axioms E1052SessionA4gm.Row730.ExpectedTypes.literal_position
#print axioms E1052SessionA4gm.Row730.ExpectedTypes.literal_original_acceptance
#print axioms E1052SessionA4gm.Row730.ExpectedTypes.literal_semantic_closure
