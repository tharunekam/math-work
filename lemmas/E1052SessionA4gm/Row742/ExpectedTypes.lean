import lemmas.E1052SessionA4gm.Row742.Accepted

/-!
# Independent literal contracts for original packet row742

Prepared by sess-20261214-0603-a4gm. These contract sources are not evidence
of successful compilation; the independent receipt records that gate.
The unchanged original certificate is written in full in both statements.
No candidate cell alias, inferred type or replacement test defines a goal.
-/

namespace E1052SessionA4gm.Row742.ExpectedTypes

theorem literal_position :
    WitegRejectedCover.ordinaryRows[73]? = some 4957 ∧
    WitegNumericInstructions.ordinaryCells[73]? = some
      0x1e00000eb01bd6c1baf47b7eef7f7fd475b58eb5e3df56eb47b476ed7db7b7b7d5ffff7fffdffff6a003ebd47b01f57af5efea3b471b6edeadbd01d5aebbd5ffff6afb5beb407abd7bfffbfffeffffbfffea8f5ffff7fffd57575a3edaffabb6800003a8ef56df475f5dd76800eb01db1bb5d6df501d6f57d07d775d75dbbbdea03afadd1d75d63ad6d7ad7bfeffbfed5ffaa3eaf5f575d6ffaffb5fdaeba83ef56bdbdebbbddef7d5a37db6b5b33 :=
  E1052SessionA4gm.Row742.position

theorem literal_original_acceptance :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 4957
      0x1e00000eb01bd6c1baf47b7eef7f7fd475b58eb5e3df56eb47b476ed7db7b7b7d5ffff7fffdffff6a003ebd47b01f57af5efea3b471b6edeadbd01d5aebbd5ffff6afb5beb407abd7bfffbfffeffffbfffea8f5ffff7fffd57575a3edaffabb6800003a8ef56df475f5dd76800eb01db1bb5d6df501d6f57d07d775d75dbbbdea03afadd1d75d63ad6d7ad7bfeffbfed5ffaa3eaf5f575d6ffaffb5fdaeba83ef56bdbdebbbddef7d5a37db6b5b33 = true :=
  E1052SessionA4gm.Row742.accepted

theorem literal_semantic_closure :
    (WitegForest.searchMode 4957 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionA4gm.Row742.closed

end E1052SessionA4gm.Row742.ExpectedTypes

#print axioms E1052SessionA4gm.Row742.position
#print axioms E1052SessionA4gm.Row742.accepted
#print axioms E1052SessionA4gm.Row742.closed
#print axioms E1052SessionA4gm.Row742.ExpectedTypes.literal_position
#print axioms E1052SessionA4gm.Row742.ExpectedTypes.literal_original_acceptance
#print axioms E1052SessionA4gm.Row742.ExpectedTypes.literal_semantic_closure
