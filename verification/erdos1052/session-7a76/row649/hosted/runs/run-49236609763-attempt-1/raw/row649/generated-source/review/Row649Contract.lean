import lemmas.E1052Session7a76.Row649.Final

/- Independent literal contract from original source at 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
   Reviewer /root; session sess-20261214-0603-7a76.
   Candidate declarations occur only on proof right-hand sides. -/

namespace E1052Session7a76.Row649Review
open WitegForest WitegNumericInstructions WitegRejectedCover

theorem position_exact : ordinaryRows[734]? = some 21997 ∧
    ordinaryCells[734]? = some 0x3ded7dac0000077fab475b75d68f5bdb7dbf56eed0746eaeb7df68fbeaed6ea009baed75db5da00ffffb576bed757ded6dd1d6ebabfed5bac7b4001f68375f6b63db7bdfdefbaffaac068fab75dfebbfdff6baed751b7deb5eedff6bf5bef5b7bd7bddbfedf63df77bead1daf6bfedbab5b37 :=
  E1052Session7a76.Row649.position

theorem accepted_exact : test .ordinary 21997 0x3ded7dac0000077fab475b75d68f5bdb7dbf56eed0746eaeb7df68fbeaed6ea009baed75db5da00ffffb576bed757ded6dd1d6ebabfed5bac7b4001f68375f6b63db7bdfdefbaffaac068fab75dfebbfdff6baed751b7deb5eedff6bf5bef5b7bd7bddbfedf63df77bead1daf6bfedbab5b37 = true :=
  E1052Session7a76.Row649.accepted

theorem closed_exact : (searchMode 21997 53 .ordinary).unresolved = 0 :=
  E1052Session7a76.Row649.closed

end E1052Session7a76.Row649Review
