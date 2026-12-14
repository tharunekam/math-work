import lemmas.E1052SessionQx4d.Row701.Final

/-!
# Independent literal contract for original Erdős 1052 packet row 701

Session sess-20261214-0559-qx4d. Independent review of the segmented proof.
These three statements are transcribed from the unchanged original
CellOrdinary4253 source at 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
They refer directly to the original definitions and full packed certificate;
no candidate-defined target or state alias occurs in an expected type.

Original search, certificate, and prior residual-interface authorship is
preserved. This file proves no other packet row or registered H3 assembly.
-/

set_option autoImplicit false

namespace E1052SessionQx4d.Row701Review

theorem position_exact :
    WitegRejectedCover.ordinaryRows[48]? = some 4253 ∧
      WitegNumericInstructions.ordinaryCells[48]? = some
        0x1ed5bafaffeaebbb5ebf7eadeb1ff7fd5b07df5000075ebed5d7abad001d7afb575eaeb5eed1d7daed7af63d7777defede83a7bef5ff6a0000dd5bab6beffbbebfb5f6effa8eba83ddf5df75fbeb77ababa887e8037d6bfffeffffaaeaeb1da03b5b46d3ddbde8faeeebb5ef5ded75ebbfbfdbdff63fdf7fdbfef5683effadadafa83d75f76faead7d5f6d30 :=
  E1052SessionQx4d.Row701.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 4253
        0x1ed5bafaffeaebbb5ebf7eadeb1ff7fd5b07df5000075ebed5d7abad001d7afb575eaeb5eed1d7daed7af63d7777defede83a7bef5ff6a0000dd5bab6beffbbebfb5f6effa8eba83ddf5df75fbeb77ababa887e8037d6bfffeffffaaeaeb1da03b5b46d3ddbde8faeeebb5ef5ded75ebbfbfdbdff63fdf7fdbfef5683effadadafa83d75f76faead7d5f6d30 = true :=
  E1052SessionQx4d.Row701.accepted

theorem closed_exact :
    (WitegForest.searchMode 4253 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionQx4d.Row701.closed

end E1052SessionQx4d.Row701Review
