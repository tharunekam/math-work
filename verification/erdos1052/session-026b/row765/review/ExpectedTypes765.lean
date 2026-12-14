import lemmas.E1052Session026b.Row765.Final

/-!
# Independent literal contracts for original Erdős 1052 packet row 765

Session sess-20261214-0607-026b.
Transcribed independently from the immutable original:
61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary5749.lean,
Git blob c4693d694827d92c8f1104c60363ea7e230ed233.

The types use original definitions, original table index 96, base 5749,
search exponent 53, ordinary mode, and the complete original literal certificate.
Its cutoff is 2^42; the original search exponent remains 53.
No candidate-defined target, cursor, or certificate alias appears in a type.
This contract covers only the original row's position/accepted/closed triple.
Original search, certificate, and residual-interface credits are preserved.
-/

set_option autoImplicit false

namespace ExpectedTypes765

theorem position_exact :
    WitegRejectedCover.ordinaryRows[96]? = some 5749 ∧
      WitegNumericInstructions.ordinaryCells[96]? = some
        0x3ded7dac01f6badb8debab6307d5b775fb6baf7d680eb68df5747001da0e03ac6edff6ad0efdbfef41dadbaffb57d77d6dff68f46df77efa000f5b75b7d747fd7af7eedff7affb5f6f5f77afbbdddbfedf63fedaefbbdf56800df6baed7db7ed7ebf6dd5a3bb5d1f6f6a03b47b5feffab680038363b76fac63bfd5d6d6fab7a375daea0f46fab71d6eda00f5dadd6ea3d763dfb775b60eebfedf6ddf5fd401dea0fabbafbafb41f5aed7addafd5bdefabad075d756c001f56eed13ae8f6fa80ddddfafed7abdafbeed2a :=
  E1052Session026b.Row765.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 5749
        0x3ded7dac01f6badb8debab6307d5b775fb6baf7d680eb68df5747001da0e03ac6edff6ad0efdbfef41dadbaffb57d77d6dff68f46df77efa000f5b75b7d747fd7af7eedff7affb5f6f5f77afbbdddbfedf63fedaefbbdf56800df6baed7db7ed7ebf6dd5a3bb5d1f6f6a03b47b5feffab680038363b76fac63bfd5d6d6fab7a375daea0f46fab71d6eda00f5dadd6ea3d763dfb775b60eebfedf6ddf5fd401dea0fabbafbafb41f5aed7addafd5bdefabad075d756c001f56eed13ae8f6fa80ddddfafed7abdafbeed2a = true :=
  E1052Session026b.Row765.accepted

theorem closed_exact :
    (WitegForest.searchMode 5749 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052Session026b.Row765.closed

end ExpectedTypes765
