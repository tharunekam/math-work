import lemmas.E1052SessionB3e8.Row706.Final

/-!
Independent literal contract for original E1052 H3 packet706.
Session sess-20261214-0606-b3e8.
Types are transcribed from original CellOrdinary15569 at61fa3e9.
The original search/certificate and f2f3/7a76 authorship are preserved.
-/

set_option autoImplicit false

namespace E1052SessionB3e8.Row706Review

theorem position_exact :
    WitegRejectedCover.ordinaryRows[474]? = some 15569 ∧
      WitegNumericInstructions.ordinaryCells[474]? = some
        0x1f6fa83ed07ad83d6de8dd076809b0136eeef56f7fefffab68ed77df757f7ff7f7ff7f7ff7ffabfeafffbffefed6d6ddb0741dbbab5fd5d7b6000ebd7bdff7fdff576ebaeed7d5d01f5d6bfffeffffbfffed5d7affabb407dadd0074746e3fd7d5b7bfefbfeafbeac6dec75eed75d76b7abfbfdb7df7aeef06dd7b5d7af5c75ebd6fb7def7dfead137d75fb6fab5b2e :=
  E1052SessionB3e8.Row706.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 15569
        0x1f6fa83ed07ad83d6de8dd076809b0136eeef56f7fefffab68ed77df757f7ff7f7ff7f7ff7ffabfeafffbffefed6d6ddb0741dbbab5fd5d7b6000ebd7bdff7fdff576ebaeed7d5d01f5d6bfffeffffbfffed5d7affabb407dadd0074746e3fd7d5b7bfefbfeafbeac6dec75eed75d76b7abfbfdb7df7aeef06dd7b5d7af5c75ebd6fb7def7dfead137d75fb6fab5b2e = true :=
  E1052SessionB3e8.Row706.accepted

theorem closed_exact :
    (WitegForest.searchMode 15569 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionB3e8.Row706.closed

end E1052SessionB3e8.Row706Review
