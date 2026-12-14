import lemmas.E1052SessionB3e8.Row680.Final

/-!
Independent literal contract for original E1052 H3 packet680.
Session sess-20261214-0606-b3e8.
Types are transcribed from original CellOrdinary10337 at61fa3e9.
The original search/certificate and f2f3/7a76 authorship are preserved.
-/

set_option autoImplicit false

namespace E1052SessionB3e8.Row680Review

theorem position_exact :
    WitegRejectedCover.ordinaryRows[265]? = some 10337 ∧
      WitegNumericInstructions.ordinaryCells[265]? = some
        0x1dffbffaba83aa718ee3b5db5b7df7d5aeb77407fd6bb4077beafbeaed7db5d6bad7bad7d75a37b476ba9effaffb51bad76beaed0001da3d5b4013d7507ad75efadaefd5d5d00741d475007ad7d6d7d5d5d6f55d6d1f56bd8eba3aebbb7eaf5ebedff5aedddbd7f6bdbdf7aeef75d77abaf6df7bdeef7fab406df6fb6fab5b35 :=
  E1052SessionB3e8.Row680.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 10337
        0x1dffbffaba83aa718ee3b5db5b7df7d5aeb77407fd6bb4077beafbeaed7db5d6bad7bad7d75a37b476ba9effaffb51bad76beaed0001da3d5b4013d7507ad75efadaefd5d5d00741d475007ad7d6d7d5d5d6f55d6d1f56bd8eba3aebbb7eaf5ebedff5aedddbd7f6bdbdf7aeef75d77abaf6df7bdeef7fab406df6fb6fab5b35 = true :=
  E1052SessionB3e8.Row680.accepted

theorem closed_exact :
    (WitegForest.searchMode 10337 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionB3e8.Row680.closed

end E1052SessionB3e8.Row680Review
