import lemmas.E1052SessionA4gm.Row728.Accepted

/-!
# Independent literal contracts for original packet row728

Prepared by sess-20261214-0603-a4gm. These contract sources are not evidence
of successful compilation; the independent receipt records that gate.
The unchanged original certificate is written in full in both statements.
No candidate cell alias, inferred type or replacement test defines a goal.
-/

namespace E1052SessionA4gm.Row728.ExpectedTypes

theorem literal_position :
    WitegRejectedCover.ordinaryRows[729]? = some 21893 ∧
    WitegNumericInstructions.ordinaryCells[729]? = some
      0x1fdb5c007d7d7bfebba3eadf7df576beadf7aef5affbfeffb56dff6eb7d6bdaed63bdf5addb6edf6a3ada30001e8efbdac76b1badadafeac7df7d58c75feffaeb76ba893eb5bbdfabb577b6ec00068eba3d7756dda00ed1d7debef5adf7faff56bead135baef7d7dbdefaeeeff41d76b7a037d5d76b7ac1beadafafebd7fdaf5f6addf7dbdbbddefbd7f7f5fd6fb7756db7bdf568edb6bededbab5b2f :=
  E1052SessionA4gm.Row728.position

theorem literal_original_acceptance :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 21893
      0x1fdb5c007d7d7bfebba3eadf7df576beadf7aef5affbfeffb56dff6eb7d6bdaed63bdf5addb6edf6a3ada30001e8efbdac76b1badadafeac7df7d58c75feffaeb76ba893eb5bbdfabb577b6ec00068eba3d7756dda00ed1d7debef5adf7faff56bead135baef7d7dbdefaeeeff41d76b7a037d5d76b7ac1beadafafebd7fdaf5f6addf7dbdbbddefbd7f7f5fd6fb7756db7bdf568edb6bededbab5b2f = true :=
  E1052SessionA4gm.Row728.accepted

theorem literal_semantic_closure :
    (WitegForest.searchMode 21893 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionA4gm.Row728.closed

end E1052SessionA4gm.Row728.ExpectedTypes

#print axioms E1052SessionA4gm.Row728.position
#print axioms E1052SessionA4gm.Row728.accepted
#print axioms E1052SessionA4gm.Row728.closed
#print axioms E1052SessionA4gm.Row728.ExpectedTypes.literal_position
#print axioms E1052SessionA4gm.Row728.ExpectedTypes.literal_original_acceptance
#print axioms E1052SessionA4gm.Row728.ExpectedTypes.literal_semantic_closure
