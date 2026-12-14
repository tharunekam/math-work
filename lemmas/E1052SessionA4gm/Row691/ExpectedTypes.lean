import lemmas.E1052SessionA4gm.Row691.Accepted

/-!
# Independent literal contracts for original packet row691

Prepared by sess-20261214-0603-a4gm. These contract sources are not evidence
of successful compilation; the independent receipt records that gate.
The unchanged original certificate is written in full in both statements.
No candidate cell alias, inferred type or replacement test defines a goal.
-/

namespace E1052SessionA4gm.Row691.ExpectedTypes

theorem literal_position :
    WitegRejectedCover.ordinaryRows[581]? = some 18341 ∧
    WitegNumericInstructions.ordinaryCells[581]? = some
      0x10f5c0076a000eb400075aed077d5f5b407ebea3dabb5dd1df5dd5bb401b01b7575d7d7dab7076d75f56dd75f7d476a0fb56f57baf7ed7fd5dabdf75b5d7b5776fed001d7da3d7475f6d63a36b7aebab5b68fa31bbfebab75bb47fdbbafbead1b7b7bd777bdbafabd741d78ebd46d77afbd7f7aebdedef76ffb5f7bead18fb6ffdad756ed34 :=
  E1052SessionA4gm.Row691.position

theorem literal_original_acceptance :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 18341
      0x10f5c0076a000eb400075aed077d5f5b407ebea3dabb5dd1df5dd5bb401b01b7575d7d7dab7076d75f56dd75f7d476a0fb56f57baf7ed7fd5dabdf75b5d7b5776fed001d7da3d7475f6d63a36b7aebab5b68fa31bbfebab75bb47fdbbafbead1b7b7bd777bdbafabd741d78ebd46d77afbd7f7aebdedef76ffb5f7bead18fb6ffdad756ed34 = true :=
  E1052SessionA4gm.Row691.accepted

theorem literal_semantic_closure :
    (WitegForest.searchMode 18341 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionA4gm.Row691.closed

end E1052SessionA4gm.Row691.ExpectedTypes

#print axioms E1052SessionA4gm.Row691.position
#print axioms E1052SessionA4gm.Row691.accepted
#print axioms E1052SessionA4gm.Row691.closed
#print axioms E1052SessionA4gm.Row691.ExpectedTypes.literal_position
#print axioms E1052SessionA4gm.Row691.ExpectedTypes.literal_original_acceptance
#print axioms E1052SessionA4gm.Row691.ExpectedTypes.literal_semantic_closure
