import lemmas.E1052SessionA4gm.Row696.Accepted

/-!
# Independent literal contracts for original packet row696

Prepared by sess-20261214-0603-a4gm. These contract sources are not evidence
of successful compilation; the independent receipt records that gate.
The unchanged original certificate is written in full in both statements.
No candidate cell alias, inferred type or replacement test defines a goal.
-/

namespace E1052SessionA4gm.Row696.ExpectedTypes

theorem literal_position :
    WitegRejectedCover.ordinaryRows[594]? = some 18593 ∧
    WitegNumericInstructions.ordinaryCells[594]? = some
      0x1800902780378efdf9dfffc7fffbfffffffea3d47fdffff51835df7efdfaa000c1b1eb68edb7676ebbea3afefbedeaeeb5ebd7d56f580003adb40637bfe368c759efbfeaef7d5ffbfab430dd1d7d78dfffeffbfffeffbfffeffffd56d8ed01dada369eedef41bbfd63e3dedebfeaeaf7aefac7bd6d7bfbfdbdff63fdf7fdbfef5683d6fbbebab5b2f :=
  E1052SessionA4gm.Row696.position

theorem literal_original_acceptance :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 18593
      0x1800902780378efdf9dfffc7fffbfffffffea3d47fdffff51835df7efdfaa000c1b1eb68edb7676ebbea3afefbedeaeeb5ebd7d56f580003adb40637bfe368c759efbfeaef7d5ffbfab430dd1d7d78dfffeffbfffeffbfffeffffd56d8ed01dada369eedef41bbfd63e3dedebfeaeaf7aefac7bd6d7bfbfdbdff63fdf7fdbfef5683d6fbbebab5b2f = true :=
  E1052SessionA4gm.Row696.accepted

theorem literal_semantic_closure :
    (WitegForest.searchMode 18593 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionA4gm.Row696.closed

end E1052SessionA4gm.Row696.ExpectedTypes

#print axioms E1052SessionA4gm.Row696.position
#print axioms E1052SessionA4gm.Row696.accepted
#print axioms E1052SessionA4gm.Row696.closed
#print axioms E1052SessionA4gm.Row696.ExpectedTypes.literal_position
#print axioms E1052SessionA4gm.Row696.ExpectedTypes.literal_original_acceptance
#print axioms E1052SessionA4gm.Row696.ExpectedTypes.literal_semantic_closure
