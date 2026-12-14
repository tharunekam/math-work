import lemmas.E1052Session1754.Row673.Final

/-!
Independent literal contracts for original E1052 H3 packet row 673.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56, lemmas/E1052H3Ced9/remaining/CellOrdinary21577.lean.
Session: sess-20261214-0557-1754. No new hypotheses.
-/

namespace E1052Session1754.Row673Review

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem position_exact : ordinaryRows[714]? = some 21577 ∧
    ordinaryCells[714]? = some 0xf007d638c6fb5fb501fd46d1c1d8eb6bfdbef51ec7defbfdbd763ead6dbbfbefa80ef7a3ac1d7ed7bd77dbddf7dbb47befbf7bfefb7fdeac1fb69eb6dd4768daeef68038c4d8e6f6fa8036bb77b47b00626c75f57edf51f7fdb1edd831edebdeeddfebfffeffffbfed5badda3ed6d1b7b7bd777bef7d5a37db6b5b30 :=
  E1052Session1754.Row673.position

theorem accepted_exact : test .ordinary 21577 0xf007d638c6fb5fb501fd46d1c1d8eb6bfdbef51ec7defbfdbd763ead6dbbfbefa80ef7a3ac1d7ed7bd77dbddf7dbb47befbf7bfefb7fdeac1fb69eb6dd4768daeef68038c4d8e6f6fa8036bb77b47b00626c75f57edf51f7fdb1edd831edebdeeddfebfffeffffbfed5badda3ed6d1b7b7bd777bef7d5a37db6b5b30 = true :=
  E1052Session1754.Row673.accepted

theorem closed_exact : (searchMode 21577 53 .ordinary).unresolved = 0 :=
  E1052Session1754.Row673.closed

end E1052Session1754.Row673Review
