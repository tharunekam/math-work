import lemmas.E1052Session9464.Row722.Final

/-!
# Independent literal contract for original Erdos 1052 packet row 722

Session sess-20261214-0558-9464.
These three statements come from the unchanged original
CellOrdinary13249.lean at 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
They refer directly to original definitions and the complete packed cell;
no candidate-defined target or state alias occurs in an expected type.

Original Witeg/d425/324f/ced9/f2f3 and inherited mathematical authorship is
preserved. The contract format derives from b74a's successful row667 packet;
full-cursor segmentation retains 7a76's method and credit.
This file asserts no other row, registered H3, or root conclusion.
-/

set_option autoImplicit false

namespace E1052Session9464.Row722Review

theorem position_exact :
    WitegRejectedCover.ordinaryRows[382]? = some 13249 ∧
      WitegNumericInstructions.ordinaryCells[382]? = some
        0x1dae3e803ebd0001f58ebea00f47d75ff51deb7aebf5ff5ff5adebeafabefa800000ddaf7d7d58eb5f6bdafabeb5a3ab6f7d4751f5afad75b7b5dafb6befeea00c18e8fab1d5ebd6bf77bdff5ff6afabaedaf6baddbb68ed6bfeffb7bdeaffb7afabea37dbad63800ed1ddb5f7d56806dd77af57d5bf575d6eb5ed7dff57576eddad6ebaed7b5befebfb77bb7bdf568ec76d77b6d6beaed36 :=
  E1052Session9464.Row722.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 13249
        0x1dae3e803ebd0001f58ebea00f47d75ff51deb7aebf5ff5ff5adebeafabefa800000ddaf7d7d58eb5f6bdafabeb5a3ab6f7d4751f5afad75b7b5dafb6befeea00c18e8fab1d5ebd6bf77bdff5ff6afabaedaf6baddbb68ed6bfeffb7bdeaffb7afabea37dbad63800ed1ddb5f7d56806dd77af57d5bf575d6eb5ed7dff57576eddad6ebaed7b5befebfb77bb7bdf568ec76d77b6d6beaed36 = true :=
  E1052Session9464.Row722.accepted

theorem closed_exact :
    (WitegForest.searchMode 13249 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052Session9464.Row722.closed

end E1052Session9464.Row722Review
