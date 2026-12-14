import lemmas.E1052Session026b.Row764.Final

/-!
# Independent literal contracts for original Erdős 1052 packet row 764

Session sess-20261214-0607-026b.
Transcribed independently from the immutable original:
61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary14653.lean,
Git blob 7193c9368ea66861e579c984a71e0a813ddfd8ad.

The types use original definitions, original table index 440, base 14653,
search exponent 53, ordinary mode, and the original literal packed certificate.
Its cutoff is 2^51; this does not change the original search exponent 53.
No candidate-defined target, cursor, or certificate alias appears in a type.
This contract covers only the original row's position/accepted/closed triple.
Original search, certificate, and residual-interface credits are preserved.
-/

set_option autoImplicit false

namespace ExpectedTypes764

theorem position_exact :
    WitegRejectedCover.ordinaryRows[440]? = some 14653 ∧
      WitegNumericInstructions.ordinaryCells[440]? = some
        0x1da3fb6b80f1effaf57449d6b40007f5ebb6f5ed7ad7f5ddf576b07adbaef41d76bfeb1dd6fbfbd6ef538e383eadafbbfd40007fdaba003af5ba3a3a3eaeb6f5adededefd75bdef57ed6ebbfabb776febfadfff7b407daeb6f56daeadb7d75d75beaeed1d6d18e0f5dd6b503ed6f5bd0eadfbf7ed7fffd5aeedf58f7ed6fbfafedde3d01ac7689d126d7fffd5b7603adf5777a0edbfffeafafeddeedef7d5a3b41eaf1edeae8df56f6beff5b1dd7a9eff4f7ec7bf7eff7faffffbfffeaeb6bedbbdb6b5b33 :=
  E1052Session026b.Row764.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 14653
        0x1da3fb6b80f1effaf57449d6b40007f5ebb6f5ed7ad7f5ddf576b07adbaef41d76bfeb1dd6fbfbd6ef538e383eadafbbfd40007fdaba003af5ba3a3a3eaeb6f5adededefd75bdef57ed6ebbfabb776febfadfff7b407daeb6f56daeadb7d75d75beaeed1d6d18e0f5dd6b503ed6f5bd0eadfbf7ed7fffd5aeedf58f7ed6fbfafedde3d01ac7689d126d7fffd5b7603adf5777a0edbfffeafafeddeedef7d5a3b41eaf1edeae8df56f6beff5b1dd7a9eff4f7ec7bf7eff7faffffbfffeaeb6bedbbdb6b5b33 = true :=
  E1052Session026b.Row764.accepted

theorem closed_exact :
    (WitegForest.searchMode 14653 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052Session026b.Row764.closed

end ExpectedTypes764
