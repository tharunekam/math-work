import lemmas.E1052SessionB74a.Row656.Final

/-!
# Independent literal contract for original Erdos 1052 packet row 656

Session sess-20261214-0559-b74a.
These three statements come from the unchanged original
CellOrdinary11617.lean at 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
They refer directly to original definitions and the complete packed cell;
no candidate-defined target or state alias occurs in an expected type.

Original Witeg/d425/324f/ced9/f2f3 and inherited mathematical authorship is
preserved. This file asserts no other row, registered H3, or root conclusion.
-/

set_option autoImplicit false

namespace E1052SessionB74a.Row656Review

theorem position_exact :
    WitegRejectedCover.ordinaryRows[310]? = some 11617 ∧
      WitegNumericInstructions.ordinaryCells[310]? = some
        0x1e00f406ebaeb7d9dbef75bfffd47775375eeff57dfeffaffffbfffea8f51000c0e8f40183d701bb1ebb06eddebb376ef7affffffffbfffffffea8df5f57683fffffffedd4018ddb6edb4eef86376dbb6dfbfc6f6f6ffffffff5ffffffff7fffffffd57d5ea3b5bdbdebbbddef7d5a37db6b5b2f :=
  E1052SessionB74a.Row656.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 11617
        0x1e00f406ebaeb7d9dbef75bfffd47775375eeff57dfeffaffffbfffea8f51000c0e8f40183d701bb1ebb06eddebb376ef7affffffffbfffffffea8df5f57683fffffffedd4018ddb6edb4eef86376dbb6dfbfc6f6f6ffffffff5ffffffff7fffffffd57d5ea3b5bdbdebbbddef7d5a37db6b5b2f = true :=
  E1052SessionB74a.Row656.accepted

theorem closed_exact :
    (WitegForest.searchMode 11617 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionB74a.Row656.closed

end E1052SessionB74a.Row656Review
