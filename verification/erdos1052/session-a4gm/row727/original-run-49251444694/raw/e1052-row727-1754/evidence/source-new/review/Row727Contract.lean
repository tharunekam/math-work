import lemmas.E1052Session1754.Row727.Final

/-!
Independent literal contracts for original E1052 H3 packet row 727.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56, lemmas/E1052H3Ced9/remaining/CellOrdinary17569.lean.
Session: sess-20261214-0557-1754. No new hypotheses.
-/

namespace E1052Session1754.Row727Review

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem position_exact : ordinaryRows[547]? = some 17569 ∧
    ordinaryCells[547]? = some 0xc6e8027a031dad756beb580009ed01fd476d758dbb7b5dadb59269bdedfd77df506f46e3edbaffbfeeac1fa93dedeb7b01b7ffdbfbffeddedfbbdbfffdff6adb768ffffbdf56d1b7b000000000600375ebdfaf7bd0001024da00375ebdfaf7bd7f5fff57fd580ebb5d5a6f5ffa003ea00ef68dfff56baefadafed1dd5afa8ddf7dbbfefb7fbf56db7aeefbd7778eef7ef7b7bfd5a031f6fb6fab5b33 :=
  E1052Session1754.Row727.position

theorem accepted_exact : test .ordinary 17569 0xc6e8027a031dad756beb580009ed01fd476d758dbb7b5dadb59269bdedfd77df506f46e3edbaffbfeeac1fa93dedeb7b01b7ffdbfbffeddedfbbdbfffdff6adb768ffffbdf56d1b7b000000000600375ebdfaf7bd0001024da00375ebdfaf7bd7f5fff57fd580ebb5d5a6f5ffa003ea00ef68dfff56baefadafed1dd5afa8ddf7dbbfefb7fbf56db7aeefbd7778eef7ef7b7bfd5a031f6fb6fab5b33 = true :=
  E1052Session1754.Row727.accepted

theorem closed_exact : (searchMode 17569 53 .ordinary).unresolved = 0 :=
  E1052Session1754.Row727.closed

end E1052Session1754.Row727Review
