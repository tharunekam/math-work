import lemmas.E1052SessionB74a.Row668.Final

/-!
# Independent literal contract for original Erdos 1052 packet row 668

Session sess-20261214-0559-b74a.
These three statements come from the unchanged original
CellOrdinary12437.lean at 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
They refer directly to original definitions and the complete packed cell;
no candidate-defined target or state alias occurs in an expected type.

Original Witeg/d425/324f/ced9/f2f3 and inherited mathematical authorship is
preserved. This file asserts no other row, registered H3, or root conclusion.
-/

set_option autoImplicit false

namespace E1052SessionB74a.Row668Review

theorem position_exact :
    WitegRejectedCover.ordinaryRows[348]? = some 12437 ∧
      WitegNumericInstructions.ordinaryCells[348]? = some
        0x3b5c07475f5bb1f6aedef575bd7eb7dfeb7d6debfb500006ffdffaaf1bbebfed5befda803ad1f51baebbeebf5a3edd475adf5b5f56bfebeb5bbbbffd40001efbedd5b7debf7507da3abb5d75ba803d1f57daf57aeadd6ebdb40758db7fd7fdaebb775d46ffbfd7abbb7df6f5ddeef7beaea0c76bedb5f56ed2d :=
  E1052SessionB74a.Row668.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 12437
        0x3b5c07475f5bb1f6aedef575bd7eb7dfeb7d6debfb500006ffdffaaf1bbebfed5befda803ad1f51baebbeebf5a3edd475adf5b5f56bfebeb5bbbbffd40001efbedd5b7debf7507da3abb5d75ba803d1f57daf57aeadd6ebdb40758db7fd7fdaebb775d46ffbfd7abbb7df6f5ddeef7beaea0c76bedb5f56ed2d = true :=
  E1052SessionB74a.Row668.accepted

theorem closed_exact :
    (WitegForest.searchMode 12437 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionB74a.Row668.closed

end E1052SessionB74a.Row668Review
