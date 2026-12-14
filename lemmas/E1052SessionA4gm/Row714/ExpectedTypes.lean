import lemmas.E1052SessionA4gm.Row714.Accepted

/-!
# Independent literal contracts for original packet row714

Prepared by sess-20261214-0603-a4gm. These contract sources are not evidence
of successful compilation; the independent receipt records that gate.
The unchanged original certificate is written in full in both statements.
No candidate cell alias, inferred type or replacement test defines a goal.
-/

namespace E1052SessionA4gm.Row714.ExpectedTypes

theorem literal_position :
    WitegRejectedCover.ordinaryRows[227]? = some 9277 ∧
    WitegNumericInstructions.ordinaryCells[227]? = some
      0x1e00ffab5df5c7bdf7ed1db5afbd7d68ed6baeb7dafb74007daebadd6df51bab7d75d6bd756b7d5da00da75a36d75dbb6b75001d60eb6df406fafb56eadf57db40001027809cff7fffd4013c001ebb5be8f5beb8ed6ef137effafd7f1d75ebdff7fdff6aeb00741b475d835a3aec75dbb75dfffeeffff7fffd56fa8fabeaeedf77aeef77bdf568ead7ffabab7475f6dad7d5f6d30 :=
  E1052SessionA4gm.Row714.position

theorem literal_original_acceptance :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 9277
      0x1e00ffab5df5c7bdf7ed1db5afbd7d68ed6baeb7dafb74007daebadd6df51bab7d75d6bd756b7d5da00da75a36d75dbb6b75001d60eb6df406fafb56eadf57db40001027809cff7fffd4013c001ebb5be8f5beb8ed6ef137effafd7f1d75ebdff7fdff6aeb00741b475d835a3aec75dbb75dfffeeffff7fffd56fa8fabeaeedf77aeef77bdf568ead7ffabab7475f6dad7d5f6d30 = true :=
  E1052SessionA4gm.Row714.accepted

theorem literal_semantic_closure :
    (WitegForest.searchMode 9277 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionA4gm.Row714.closed

end E1052SessionA4gm.Row714.ExpectedTypes

#print axioms E1052SessionA4gm.Row714.position
#print axioms E1052SessionA4gm.Row714.accepted
#print axioms E1052SessionA4gm.Row714.closed
#print axioms E1052SessionA4gm.Row714.ExpectedTypes.literal_position
#print axioms E1052SessionA4gm.Row714.ExpectedTypes.literal_original_acceptance
#print axioms E1052SessionA4gm.Row714.ExpectedTypes.literal_semantic_closure
