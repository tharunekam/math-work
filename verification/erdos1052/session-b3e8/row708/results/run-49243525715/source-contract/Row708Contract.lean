import lemmas.E1052SessionB3e8.Row708.Final

/-!
Independent literal contract for original E1052 H3 packet708.
Session sess-20261214-0606-b3e8.
Types are transcribed from original CellOrdinary15661 at61fa3e9.
The original search/certificate and f2f3/7a76 authorship are preserved.
-/

set_option autoImplicit false

namespace E1052SessionB3e8.Row708Review

theorem position_exact :
    WitegRejectedCover.ordinaryRows[479]? = some 15661 ∧
      WitegNumericInstructions.ordinaryCells[479]? = some
        0x9b8ffae8eb6ddb5dedea383b76edafbeafbb6b43b6dddafb5dbb6f56fdaffab476dd776edfea3ff5d1ffae8f475d77afb5d77abddadd7b76003f5faf47fea37ebf5ea0f6ffafad7df506e893d6ef7bd7fdff55dafbeed6e3add7faeff5ff547fd075d6ffaffd7d6faff7d7fbfebfed5b6ed1ff7beebead1b7b7bd7778edf6f7aeef7defab47d8c76bdafb6fb6d6beaed31 :=
  E1052SessionB3e8.Row708.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 15661
        0x9b8ffae8eb6ddb5dedea383b76edafbeafbb6b43b6dddafb5dbb6f56fdaffab476dd776edfea3ff5d1ffae8f475d77afb5d77abddadd7b76003f5faf47fea37ebf5ea0f6ffafad7df506e893d6ef7bd7fdff55dafbeed6e3add7faeff5ff547fd075d6ffaffd7d6faff7d7fbfebfed5b6ed1ff7beebead1b7b7bd7778edf6f7aeef7defab47d8c76bdafb6fb6d6beaed31 = true :=
  E1052SessionB3e8.Row708.accepted

theorem closed_exact :
    (WitegForest.searchMode 15661 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionB3e8.Row708.closed

end E1052SessionB3e8.Row708Review
