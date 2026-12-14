import lemmas.E1052Session7a76.Row607.Final

/-!
# Independent literal contract for original Erdős 1052 packet row 607

Session sess-20261214-0603-7a76. Independent review of the segmented proof.
These three statements are transcribed from the unchanged original
CellSixHoles22621 source at 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
They refer directly to the original definitions and full packed certificate;
no candidate-defined target or state alias occurs in an expected type.

Original search, certificate, and prior residual-interface authorship is
preserved. This file proves no other packet row or registered H3 assembly.
-/

set_option autoImplicit false

namespace E1052Session7a76.Row607Review

theorem position_exact :
    WitegRejectedCover.sixHoleRows[66]? = some 22621 ∧
      WitegNumericInstructions.sixHolesCells[66]? = some
        0xf01836db7bd1f5d6edef5d6f7df6ebbc7bebef7defa831f57b5f57bdda31d78dddaeff7fd01f56f763777ebfeffaffbfebabefbfab0006f5dac3760ddbbd5ef7df7df7dbeff7dfeffbfeffbfeffaadd6ed1ff7fbfeaead1b7b7bd777bef7d5a37db6b5b37 :=
  E1052Session7a76.Row607.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.sixHoles 22621
        0xf01836db7bd1f5d6edef5d6f7df6ebbc7bebef7defa831f57b5f57bdda31d78dddaeff7fd01f56f763777ebfeffaffbfebabefbfab0006f5dac3760ddbbd5ef7df7df7dbeff7dfeffbfeffbfeffaadd6ed1ff7fbfeaead1b7b7bd777bef7d5a37db6b5b37 = true :=
  E1052Session7a76.Row607.accepted

theorem closed_exact :
    (WitegForest.searchMode 22621 53 WitegForest.Mode.sixHoles).unresolved = 0 :=
  E1052Session7a76.Row607.closed

end E1052Session7a76.Row607Review
