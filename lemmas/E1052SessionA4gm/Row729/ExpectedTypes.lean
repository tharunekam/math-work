import lemmas.E1052SessionA4gm.Row729.Accepted

/-!
# Independent literal contracts for original packet row729

Prepared by sess-20261214-0603-a4gm. These contract sources are not evidence
of successful compilation; the independent receipt records that gate.
The unchanged original certificate is written in full in both statements.
No candidate cell alias, inferred type or replacement test defines a goal.
-/

namespace E1052SessionA4gm.Row729.ExpectedTypes

theorem literal_position :
    WitegRejectedCover.ordinaryRows[165]? = some 7537 ∧
    WitegNumericInstructions.ordinaryCells[165]? = some
      0x7df6bd7fd6b47daeeaed75ebb71fab5f5afbd5b7aebf7bfb6eeaef5dda0f53bb5defadafbeafd5f7ff7ff7ff57d5d4001b60e0ef1dbffea3d6fffa8e8fba83ad821f58fb7f57f7abadbb741d0637d63dfd77b575ed803feffabbb7beafbead8031368675d7fffdffff55b6ed1d7dad1b7b07d6b7adfb5da3eb5d6bd6fdaebd5fdfedbefbd7778ffabfeadf6fef7dfead1d76fb44ddadd7edbead76bed31 :=
  E1052SessionA4gm.Row729.position

theorem literal_original_acceptance :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 7537
      0x7df6bd7fd6b47daeeaed75ebb71fab5f5afbd5b7aebf7bfb6eeaef5dda0f53bb5defadafbeafd5f7ff7ff7ff57d5d4001b60e0ef1dbffea3d6fffa8e8fba83ad821f58fb7f57f7abadbb741d0637d63dfd77b575ed803feffabbb7beafbead8031368675d7fffdffff55b6ed1d7dad1b7b07d6b7adfb5da3eb5d6bd6fdaebd5fdfedbefbd7778ffabfeadf6fef7dfead1d76fb44ddadd7edbead76bed31 = true :=
  E1052SessionA4gm.Row729.accepted

theorem literal_semantic_closure :
    (WitegForest.searchMode 7537 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionA4gm.Row729.closed

end E1052SessionA4gm.Row729.ExpectedTypes

#print axioms E1052SessionA4gm.Row729.position
#print axioms E1052SessionA4gm.Row729.accepted
#print axioms E1052SessionA4gm.Row729.closed
#print axioms E1052SessionA4gm.Row729.ExpectedTypes.literal_position
#print axioms E1052SessionA4gm.Row729.ExpectedTypes.literal_original_acceptance
#print axioms E1052SessionA4gm.Row729.ExpectedTypes.literal_semantic_closure
