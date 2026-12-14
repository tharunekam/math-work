import lemmas.E1052Session026b.Row759.Final

/-!
# Independent literal contracts for original Erdős 1052 packet row 759

Session sess-20261214-0607-026b.
Transcribed independently from the immutable original:
61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary8521.lean,
Git blob 8a17eba428faaa65d9989ca22674f75f9582c64e.

The types use original definitions, original table index 197, base 8521,
exponent 53, ordinary mode, and the original literal packed certificate.
No candidate-defined target, cursor, or certificate alias appears in a type.
This contract covers only the original row's position/accepted/closed triple.
Original search, certificate, and residual-interface credits are preserved.
-/

set_option autoImplicit false

namespace ExpectedTypes759

theorem position_exact :
    WitegRejectedCover.ordinaryRows[197]? = some 8521 ∧
      WitegNumericInstructions.ordinaryCells[197]? = some
        0x76b83da03efb8031e803a3bb5d41bb7ddfbdabaebbbeaeae800c6fed5d5dea03f7ea3daeba3bbd5d1d758faefa00dbeefadbeeefbfab8ddb7751eafadd07d5e8efbd5b6d77ad6ebed7a83eda03fd41fea0dddaf7d776ad183daea31ffd6d7ff55f07803d580f56ddffaf6bedaffeffeabbeafbdbdbaf7ddbdbeaf7af5bed07abad6d37f55d5d5ddbaeb7aeef5001a37df6bafab6d1ded6b5b6bfeffdab63efbbfeb5f6fad6d76da3ada376aeedddbd777bbdefab41f7af6beda3b5f6dad7d5f6d35 :=
  E1052Session026b.Row759.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 8521
        0x76b83da03efb8031e803a3bb5d41bb7ddfbdabaebbbeaeae800c6fed5d5dea03f7ea3daeba3bbd5d1d758faefa00dbeefadbeeefbfab8ddb7751eafadd07d5e8efbd5b6d77ad6ebed7a83eda03fd41fea0dddaf7d776ad183daea31ffd6d7ff55f07803d580f56ddffaf6bedaffeffeabbeafbdbdbaf7ddbdbeaf7af5bed07abad6d37f55d5d5ddbaeb7aeef5001a37df6bafab6d1ded6b5b6bfeffdab63efbbfeb5f6fad6d76da3ada376aeedddbd777bbdefab41f7af6beda3b5f6dad7d5f6d35 = true :=
  E1052Session026b.Row759.accepted

theorem closed_exact :
    (WitegForest.searchMode 8521 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052Session026b.Row759.closed

end ExpectedTypes759
