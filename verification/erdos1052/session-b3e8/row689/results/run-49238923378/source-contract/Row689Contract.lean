import lemmas.E1052SessionB3e8.Row689.Final

/-!
Independent literal contract for original E1052 H3 packet689.
Session sess-20261214-0606-b3e8.
Types are transcribed from original CellOrdinary15737 at61fa3e9.
The original search/certificate and f2f3/7a76 authorship are preserved.
-/

set_option autoImplicit false

namespace E1052SessionB3e8.Row689Review

theorem position_exact :
    WitegRejectedCover.ordinaryRows[480]? = some 15737 ∧
      WitegNumericInstructions.ordinaryCells[480]? = some
        0xfa83ea3a3bf8efeffaeb76eed7fd8318dddaffbfeffb7db5bf57ff7ff7ff6b7ffdfff7f6b6b6ed8310fb6b7db5b6f5f6bb5aebdb007471d47bd1d75b7a9d75baf7fdff7fd5db775f7beac78db68e8da6f7fdff7fd7fffdffff7fffdab6dda3ed6d1b7b1dd75db7abfbfdb7df7aeef1f5df6fef7dfead131b463a37df7d5b75fb6fab5b32 :=
  E1052SessionB3e8.Row689.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 15737
        0xfa83ea3a3bf8efeffaeb76eed7fd8318dddaffbfeffb7db5bf57ff7ff7ff6b7ffdfff7f6b6b6ed8310fb6b7db5b6f5f6bb5aebdb007471d47bd1d75b7a9d75baf7fdff7fd5db775f7beac78db68e8da6f7fdff7fd7fffdffff7fffdab6dda3ed6d1b7b1dd75db7abfbfdb7df7aeef1f5df6fef7dfead131b463a37df7d5b75fb6fab5b32 = true :=
  E1052SessionB3e8.Row689.accepted

theorem closed_exact :
    (WitegForest.searchMode 15737 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionB3e8.Row689.closed

end E1052SessionB3e8.Row689Review
