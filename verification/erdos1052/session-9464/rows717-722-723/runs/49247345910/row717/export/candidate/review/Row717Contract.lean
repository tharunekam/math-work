import lemmas.E1052Session9464.Row717.Final

/-!
# Independent literal contract for original Erdos 1052 packet row 717

Session sess-20261214-0558-9464.
These three statements come from the unchanged original
CellOrdinary3041.lean at 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
They refer directly to original definitions and the complete packed cell;
no candidate-defined target or state alias occurs in an expected type.

Original Witeg/d425/324f/ced9/f2f3 and inherited mathematical authorship is
preserved. This literal contract adapts the accepted Row656 guard by sessionb74a.
This file asserts no other row, registered H3, or root conclusion.
-/

set_option autoImplicit false

namespace E1052Session9464.Row717Review

theorem position_exact :
    WitegRejectedCover.ordinaryRows[13]? = some 3041 ∧
      WitegNumericInstructions.ordinaryCells[13]? = some
        0x76b80eb57d6fa00fb5d60fab77d1db6badbea0fd7506e0ef51f46eb5baff56fa8ef7d5d6fa00ef5bc1f5bbe8375bb7d1dd76d75eefbef6fbd5ffff6f51dda7d5bdff76ff7fdf7fdfeaf7d6800ffb563ac6d00007d7df6f51d803abbaba3aed01d741d6ed77fabb01d5f6bebeadbedfeafbf7ffeffffdffffbffff6bfebabbb7dffff6bdf5ebdbbddef7d5a0ed7db6b5ff5b5ded31 :=
  E1052Session9464.Row717.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 3041
        0x76b80eb57d6fa00fb5d60fab77d1db6badbea0fd7506e0ef51f46eb5baff56fa8ef7d5d6fa00ef5bc1f5bbe8375bb7d1dd76d75eefbef6fbd5ffff6f51dda7d5bdff76ff7fdf7fdfeaf7d6800ffb563ac6d00007d7df6f51d803abbaba3aed01d741d6ed77fabb01d5f6bebeadbedfeafbf7ffeffffdffffbffff6bfebabbb7dffff6bdf5ebdbbddef7d5a0ed7db6b5ff5b5ded31 = true :=
  E1052Session9464.Row717.accepted

theorem closed_exact :
    (WitegForest.searchMode 3041 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052Session9464.Row717.closed

end E1052Session9464.Row717Review
