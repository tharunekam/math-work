import lemmas.E1052Session026b.Row700.Final

/-!
# Independent literal contract for original Erdős 1052 packet row 700

Session sess-20261214-0607-026b.
Transcribed independently from the immutable original:
61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary22133.lean,
Git blob 598a6642a34c8356675c0f2e43eb935e3435ee38.

The types use original definitions, original table index 741, base 22133,
exponent 53, ordinary mode, and the original literal packed certificate.
No candidate-defined target, cursor, or certificate alias appears in a type.
This contract covers only the original row's position/accepted/closed triple.
Original search, certificates, and residual-interface credits are preserved.
-/

set_option autoImplicit false

namespace ExpectedTypes700

theorem position_exact :
    WitegRejectedCover.ordinaryRows[741]? = some 22133 ∧
      WitegNumericInstructions.ordinaryCells[741]? = some
        0x7f6d700000007d0007a0f46ed1b75ffe034fa9dbeb03d6dbeba9f56035b7dfff577beaffffffbffffff6ad0ceba0ed6c75efade6dd6f7f9d7bb77fefff7fffffddbbfffffffffffbfffffeab6dd63dda3b5b460003b5da3adafb5d1bb7edafbd5fd6b07760dbb6ff8dbfdff57f558ddfead7db7603aadb076ef7befbebfb77bb6f7bead1db6bedbab5b36 :=
  E1052Session026b.Row700.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 22133
        0x7f6d700000007d0007a0f46ed1b75ffe034fa9dbeb03d6dbeba9f56035b7dfff577beaffffffbffffff6ad0ceba0ed6c75efade6dd6f7f9d7bb77fefff7fffffddbbfffffffffffbfffffeab6dd63dda3b5b460003b5da3adafb5d1bb7edafbd5fd6b07760dbb6ff8dbfdff57f558ddfead7db7603aadb076ef7befbebfb77bb6f7bead1db6bedbab5b36 = true :=
  E1052Session026b.Row700.accepted

theorem closed_exact :
    (WitegForest.searchMode 22133 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052Session026b.Row700.closed

end ExpectedTypes700
