import lemmas.E1052Session026b.Row698.Final

/-!
# Independent literal contract for original Erdős 1052 packet row 698

Session sess-20261214-0607-026b.
Transcribed independently from the immutable original:
61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary14437.lean,
Git blob 44d7ba148dad903eaf5e30a631dcb189368f2715.

The types use original definitions, original table index 429, base 14437,
exponent 53, ordinary mode, and the original literal packed certificate.
No candidate-defined target, cursor, or certificate alias appears in a type.
This contract covers only the original row's position/accepted/closed triple.
Original search, certificates, and residual-interface credits are preserved.
-/

set_option autoImplicit false

namespace ExpectedTypes698

theorem position_exact :
    WitegRejectedCover.ordinaryRows[429]? = some 14437 ∧
      WitegNumericInstructions.ordinaryCells[429]? = some
        0x1edebeb0001e80e8ed75b5ff7fd4746dbbabdefabfeffbfeffad6869ba00035a00c75a306273fc75bdfadfeffffaffffb56eb01ed1e8e3da38eebfffedaeadda368ffffbfffeffffb7dd7d5a36f5efbd75d75ef5ef5debdf7bfec75efadb5ff6d6b77f7ddff7ab46f47df506ef477407b5d1f5ba86ebaed7adc1bafab83d75eb775dad6f7ddbab5b3a :=
  E1052Session026b.Row698.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 14437
        0x1edebeb0001e80e8ed75b5ff7fd4746dbbabdefabfeffbfeffad6869ba00035a00c75a306273fc75bdfadfeffffaffffb56eb01ed1e8e3da38eebfffedaeadda368ffffbfffeffffb7dd7d5a36f5efbd75d75ef5ef5debdf7bfec75efadb5ff6d6b77f7ddff7ab46f47df506ef477407b5d1f5ba86ebaed7adc1bafab83d75eb775dad6f7ddbab5b3a = true :=
  E1052Session026b.Row698.accepted

theorem closed_exact :
    (WitegForest.searchMode 14437 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052Session026b.Row698.closed

end ExpectedTypes698
