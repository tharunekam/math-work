import lemmas.E1052Session7a76.Row643.Final

/-!
Independent literal contract for original Erdős 1052 packet row 643.
Session sess-20261214-0603-7a76; reviewer /root/lean_setup.
The exact table position, packed acceptance, and search closure below
are transcribed from immutable original CellSixHoles3253.lean
at 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Expected types name only the original definitions and literal certificate.
Candidate declaration names occur only as proof terms.
This module establishes no other row or registered H3 assembly.
-/

set_option autoImplicit false

namespace E1052Session7a76.Row643Review

theorem position_exact :
    WitegRejectedCover.sixHoleRows[6]? = some 3253 ∧
      WitegNumericInstructions.sixHolesCells[6]? = some
        0x780d83ab7df6fdf6fabefa8ed1b75ddbefbeb58c60ddf47adbd7da800e8eddb46c76eda3b7bea000c6d1d6ddc6dddf501db41d1d75efebda8ebaed5defbedf41bdf7dbe8ed76bed1daed7dbb776eebfed5baebdaeda0ebaf5effbfedff7bafef568dd5ddbdebbbddef7d5a37db6b5b3c :=
  E1052Session7a76.Row643.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.sixHoles 3253
        0x780d83ab7df6fdf6fabefa8ed1b75ddbefbeb58c60ddf47adbd7da800e8eddb46c76eda3b7bea000c6d1d6ddc6dddf501db41d1d75efebda8ebaed5defbedf41bdf7dbe8ed76bed1daed7dbb776eebfed5baebdaeda0ebaf5effbfedff7bafef568dd5ddbdebbbddef7d5a37db6b5b3c = true :=
  E1052Session7a76.Row643.accepted

theorem closed_exact :
    (WitegForest.searchMode 3253 53 WitegForest.Mode.sixHoles).unresolved = 0 :=
  E1052Session7a76.Row643.closed

end E1052Session7a76.Row643Review
