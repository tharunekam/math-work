import lemmas.E1052Session7a76.Row646.Final

/-!
Independent literal contract for original Erdős 1052 packet row 646.
Session sess-20261214-0603-7a76; reviewer /root/lean_setup.
The exact table position, packed acceptance, and search closure below
are transcribed from immutable original CellSixHoles6553.lean
at 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Expected types name only the original definitions and literal certificate.
Candidate declaration names occur only as proof terms.
This module establishes no other row or registered H3 assembly.
-/

set_option autoImplicit false

namespace E1052Session7a76.Row646Review

theorem position_exact :
    WitegRejectedCover.sixHoleRows[20]? = some 6553 ∧
      WitegNumericInstructions.sixHolesCells[20]? = some
        0xf000063ad76b6bfdff5007fd6beaebaec7576e80c60876f575afb46db5dbbe80c01d58eadf6b1eb7d5b7beb77adbdf500d4757fb5aebaec6bb75ddbdf76bb6f7d7b7d5d58307476c75bf40063d1db7d5b7ebfeabfffeffffaadd6ffabb41daed6bfed68dbdbdebbbddef7d5a37db6b5b38 :=
  E1052Session7a76.Row646.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.sixHoles 6553
        0xf000063ad76b6bfdff5007fd6beaebaec7576e80c60876f575afb46db5dbbe80c01d58eadf6b1eb7d5b7beb77adbdf500d4757fb5aebaec6bb75ddbdf76bb6f7d7b7d5d58307476c75bf40063d1db7d5b7ebfeabfffeffffaadd6ffabb41daed6bfed68dbdbdebbbddef7d5a37db6b5b38 = true :=
  E1052Session7a76.Row646.accepted

theorem closed_exact :
    (WitegForest.searchMode 6553 53 WitegForest.Mode.sixHoles).unresolved = 0 :=
  E1052Session7a76.Row646.closed

end E1052Session7a76.Row646Review
