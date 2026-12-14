import lemmas.E1052Session026b.Row736.Final

/-!
# Independent literal contract for original Erdős 1052 packet row 736

Session sess-20261214-0607-026b.
Transcribed independently from the immutable original:
61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary19853.lean,
Git blob db1ea806ca9eb0a092a57842a5d474560df53565.

The types use original definitions, original table index 640, base 19853,
exponent 53, ordinary mode, and the original literal packed certificate.
No candidate-defined target, cursor, or certificate alias appears in a type.
This contract covers only the original row's position/accepted/closed triple.
Original search, certificates, and residual-interface credits are preserved.
-/

set_option autoImplicit false

namespace ExpectedTypes736

theorem position_exact :
    WitegRejectedCover.ordinaryRows[640]? = some 19853 ∧
      WitegNumericInstructions.ordinaryCells[640]? = some
        0x40fd75b6b6fd5d7ab80c7fd5ad0751ff56b47d1d7b58f6d6fa000ec7bf6b41daf7d5ff7fd5a249f56d00757d476b5dafb5f51faeb1bdac7dfe89d4ebdac7d7b75bbd7df683b5a3ad077ed6fb5a4eb5aeb5f577bfbfb501d5feffabb7beaead0f4775affffbfffeab6dda3b5b46dedef5dde03a09d1d69bda3feaffad63b7a3bb401eb18ddddbc007680fafadfdfdbffefee89b5ff6b5beff6fef76fbdf568c7db076ffb5aeadd2f :=
  E1052Session026b.Row736.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 19853
        0x40fd75b6b6fd5d7ab80c7fd5ad0751ff56b47d1d7b58f6d6fa000ec7bf6b41daf7d5ff7fd5a249f56d00757d476b5dafb5f51faeb1bdac7dfe89d4ebdac7d7b75bbd7df683b5a3ad077ed6fb5a4eb5aeb5f577bfbfb501d5feffabb7beaead0f4775affffbfffeab6dda3b5b46dedef5dde03a09d1d69bda3feaffad63b7a3bb401eb18ddddbc007680fafadfdfdbffefee89b5ff6b5beff6fef76fbdf568c7db076ffb5aeadd2f = true :=
  E1052Session026b.Row736.accepted

theorem closed_exact :
    (WitegForest.searchMode 19853 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052Session026b.Row736.closed

end ExpectedTypes736
