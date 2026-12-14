import lemmas.E1052Session9464.Row723.Final

/-!
# Independent literal contract for original Erdos 1052 packet row 723

Session sess-20261214-0558-9464.
These three statements come directly from the unchanged original
CellSixHoles7517.lean at 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Expected types use original definitions and the complete packed certificate.

Original Witeg/d425/324f/ced9 mathematical authorship is preserved.
Residual composition and the cached adapter are by f2f3.
Segmentation method is by 7a76; generator/emitter adaptation retains b74a credit.
This contract concerns only this original row, without an H3 or root conclusion.
-/

set_option autoImplicit false

namespace E1052Session9464.Row723Review

theorem position_exact :
    WitegRejectedCover.sixHoleRows[24]? = some 7517 ∧
      WitegNumericInstructions.sixHolesCells[24]? = some
        0x3debd7d60000000e800ec631ff501bbdf5ef6eeb58fbeaeb63fead7dbd5b6bab7d76f7d503c7ad6d8eaeebb7d7b4060eedafabedd407768eaebb5bd7fd5f57abfffeabb5ddaeda3feffffad1d75b475d5ddaf7dea07e8ebb5ddbdbef51d76800f4775d7df5777ddf5f6edad6d8ebadf7dafbed76edebdebbd7bef7fda7d5b1ebd6dbff55bbaeefdf77fdead1f7fd5e8ddaebd75eb7ddbab5b39 :=
  E1052Session9464.Row723.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.sixHoles 7517
        0x3debd7d60000000e800ec631ff501bbdf5ef6eeb58fbeaeb63fead7dbd5b6bab7d76f7d503c7ad6d8eaeebb7d7b4060eedafabedd407768eaebb5bd7fd5f57abfffeabb5ddaeda3feffffad1d75b475d5ddaf7dea07e8ebb5ddbdbef51d76800f4775d7df5777ddf5f6edad6d8ebadf7dafbed76edebdebbd7bef7fda7d5b1ebd6dbff55bbaeefdf77fdead1f7fd5e8ddaebd75eb7ddbab5b39 = true :=
  E1052Session9464.Row723.accepted

theorem closed_exact :
    (WitegForest.searchMode 7517 53 WitegForest.Mode.sixHoles).unresolved = 0 :=
  E1052Session9464.Row723.closed

end E1052Session9464.Row723Review
