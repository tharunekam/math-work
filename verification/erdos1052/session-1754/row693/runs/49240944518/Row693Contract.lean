import lemmas.E1052Session1754.Row693.Final

/-!
Independent literal contracts for original E1052 H3 packet row 693.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56, lemmas/E1052H3Ced9/remaining/CellOrdinary3209.lean.
Session: sess-20261214-0557-1754. No new hypotheses.
-/

namespace E1052Session1754.Row693Review

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem position_exact : ordinaryRows[16]? = some 3209 ∧
    ordinaryCells[16]? = some 0xdc1f7ab83afbd5defeda003efabadf506b1bebeb5ff6afa8000000000fa8ff5e3edd5ddda3dbeddedddedddff47ab7adbda3fd7ffbfeffffb4004fabbafad0074063da37d5ea7675bdff57dbfffeffffdbbea83d13a37b47adf7df5747afbeafbd5f5beafaebeaed01ff7fdbd5d6fa8fbdf5f6bb77d6babbb7bd777bbdefaba89bedb5f56ed33 :=
  E1052Session1754.Row693.position

theorem accepted_exact : test .ordinary 3209 0xdc1f7ab83afbd5defeda003efabadf506b1bebeb5ff6afa8000000000fa8ff5e3edd5ddda3dbeddedddedddff47ab7adbda3fd7ffbfeffffb4004fabbafad0074063da37d5ea7675bdff57dbfffeffffdbbea83d13a37b47adf7df5747afbeafbd5f5beafaebeaed01ff7fdbd5d6fa8fbdf5f6bb77d6babbb7bd777bbdefaba89bedb5f56ed33 = true :=
  E1052Session1754.Row693.accepted

theorem closed_exact : (searchMode 3209 53 .ordinary).unresolved = 0 :=
  E1052Session1754.Row693.closed

end E1052Session1754.Row693Review
