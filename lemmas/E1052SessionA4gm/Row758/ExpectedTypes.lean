import lemmas.E1052SessionA4gm.Row758.Accepted

/-!
# Independent literal contracts for original packet row758

Prepared by sess-20261214-0603-a4gm. These contract sources are not evidence
of successful compilation; the independent receipt records that gate.
The unchanged original certificate is written in full in both statements.
No candidate cell alias, inferred type or replacement test defines a goal.
-/

namespace E1052SessionA4gm.Row758.ExpectedTypes

theorem literal_position :
    WitegRejectedCover.ordinaryRows[232]? = some 9397 ∧
    WitegNumericInstructions.ordinaryCells[232]? = some
      0x3ae000e8ebaebac1ebb68375f56f51dafa800c603ebed5eedbbd5d6a75bb77fa8edbed5edf51d1eead7fdaffb6a3d5ffff5aed7575756df6803a000eedf5ff7fd51ea3f57d775f518ddf5b683a3df7d637dbbebbb76edf5dbb7d7f57ffdfffb6e0f51eaebea3777d5baeb7dbbea03ed75b75f5ff5ad6bd756df5bdaedb475b46ed5ddbbb7aeef77bdf568e003e8e8eadf51babeadeaeba00f5d77dd7df56003ea3d1bbebd5d7518c7a3d77d1efba0f6bbaef7daebb5d6ea3b5f6dad7d5f6d35 :=
  E1052SessionA4gm.Row758.position

theorem literal_original_acceptance :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 9397
      0x3ae000e8ebaebac1ebb68375f56f51dafa800c603ebed5eedbbd5d6a75bb77fa8edbed5edf51d1eead7fdaffb6a3d5ffff5aed7575756df6803a000eedf5ff7fd51ea3f57d775f518ddf5b683a3df7d637dbbebbb76edf5dbb7d7f57ffdfffb6e0f51eaebea3777d5baeb7dbbea03ed75b75f5ff5ad6bd756df5bdaedb475b46ed5ddbbb7aeef77bdf568e003e8e8eadf51babeadeaeba00f5d77dd7df56003ea3d1bbebd5d7518c7a3d77d1efba0f6bbaef7daebb5d6ea3b5f6dad7d5f6d35 = true :=
  E1052SessionA4gm.Row758.accepted

theorem literal_semantic_closure :
    (WitegForest.searchMode 9397 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionA4gm.Row758.closed

end E1052SessionA4gm.Row758.ExpectedTypes

#print axioms E1052SessionA4gm.Row758.position
#print axioms E1052SessionA4gm.Row758.accepted
#print axioms E1052SessionA4gm.Row758.closed
#print axioms E1052SessionA4gm.Row758.ExpectedTypes.literal_position
#print axioms E1052SessionA4gm.Row758.ExpectedTypes.literal_original_acceptance
#print axioms E1052SessionA4gm.Row758.ExpectedTypes.literal_semantic_closure
