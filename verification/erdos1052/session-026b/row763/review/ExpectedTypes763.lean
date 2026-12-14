import lemmas.E1052Session026b.Row763.Final

/-!
# Independent literal contracts for original Erdős 1052 packet row 763

Session sess-20261214-0607-026b.
Transcribed independently from the immutable original:
61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary7229.lean,
Git blob aba1cd920469f20e4c69d5fef792f868c2bf4234.

The types use original definitions, original table index 152, base 7229,
search exponent 53, ordinary mode, and the complete original literal certificate.
Its cutoff is 2^49; the original search exponent remains 53.
No candidate-defined target, cursor, or certificate alias appears in a type.
This contract covers only the original row's position/accepted/closed triple.
Original search, certificate, and residual-interface credits are preserved.
-/

set_option autoImplicit false

namespace ExpectedTypes763

theorem position_exact :
    WitegRejectedCover.ordinaryRows[152]? = some 7229 ∧
      WitegNumericInstructions.ordinaryCells[152]? = some
        0x276b80038fab74637b77bfe80eb63ad6f7dff5f7afbdf7febefb5defefefedf7d5d40768e83d6fabbd7d6beac76daf41db5b71d01e375beadbadf1bd8dedf57f7dff7f7feab6f1b5ef6f57fd6edebd6fb401f5a341f5137401d1efaffb7fdb5a27bfeffbfea375dd77beaffbfeffb7d5b80d8ebad01f7ddf51d89deefa8e8f1fffe3aeaff5feffffaffffbfffeffffbfffeab75bb47fffdbbafab46dedef5dde3eadd5ddb1bd777bef7d5a30004f07576beaed7a3fdff57bded5d1bd6d7db7db6b5b31 :=
  E1052Session026b.Row763.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 7229
        0x276b80038fab74637b77bfe80eb63ad6f7dff5f7afbdf7febefb5defefefedf7d5d40768e83d6fabbd7d6beac76daf41db5b71d01e375beadbadf1bd8dedf57f7dff7f7feab6f1b5ef6f57fd6edebd6fb401f5a341f5137401d1efaffb7fdb5a27bfeffbfea375dd77beaffbfeffb7d5b80d8ebad01f7ddf51d89deefa8e8f1fffe3aeaff5feffffaffffbfffeffffbfffeab75bb47fffdbbafab46dedef5dde3eadd5ddb1bd777bef7d5a30004f07576beaed7a3fdff57bded5d1bd6d7db7db6b5b31 = true :=
  E1052Session026b.Row763.accepted

theorem closed_exact :
    (WitegForest.searchMode 7229 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052Session026b.Row763.closed

end ExpectedTypes763
