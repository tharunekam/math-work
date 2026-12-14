import lemmas.E1052SessionDf99.Row718.Final

/-!
# Literal original target contracts for E1052 packet row 718
Session: sess-20261214-0410-df99.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary19961.lean.
These expected types use the original definitions and full literal certificate.
The candidate's cursor aliases do not occur in any expected type.
Original Witeg/d425/324f/ced9/f2f3 and row607 pattern authorship is preserved.
This is a separately stated literal type check, pending independent review.
-/

set_option autoImplicit false

namespace E1052SessionDf99.Row718Review

theorem position_exact :
    WitegRejectedCover.ordinaryRows[645]? = some 19961 ∧
      WitegNumericInstructions.ordinaryCells[645]? = some
        0x4eaed6003add7583aeb6f51f55df576aefabebeba0fd5fbebf5efd5eae00c0007d575d7b68c000777f57dabb76d7daf5b6beff5beb60276800e37fd5d53b404f5bfeaea9fb5b680eeadbbaeac7d1b6b5f7dfeb7dfeff7faffffabeff5b7afed401daed6bed1d7db5baebd07a3e8faeffaeadd6ed1ff6eebead1b7b7bd7778f7fffab6debbef7f6ddedf7bead180eafb6ed6daeadd37 :=
  E1052H3Ced9.Remaining.Ordinary19961.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 19961
        0x4eaed6003add7583aeb6f51f55df576aefabebeba0fd5fbebf5efd5eae00c0007d575d7b68c000777f57dabb76d7daf5b6beff5beb60276800e37fd5d53b404f5bfeaea9fb5b680eeadbbaeac7d1b6b5f7dfeb7dfeff7faffffabeff5b7afed401daed6bed1d7db5baebd07a3e8faeffaeadd6ed1ff6eebead1b7b7bd7778f7fffab6debbef7f6ddedf7bead180eafb6ed6daeadd37 = true :=
  E1052H3Ced9.Remaining.Ordinary19961.accepted

theorem closed_exact :
    (WitegForest.searchMode 19961 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052H3Ced9.Remaining.Ordinary19961.closed

end E1052SessionDf99.Row718Review
