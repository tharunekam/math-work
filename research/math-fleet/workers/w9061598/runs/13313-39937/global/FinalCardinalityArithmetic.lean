prelude
import Init.Omega

namespace E1052LowRankCardinality

theorem rank_five_terminal {binary other spare : Nat}
    (hmin : 3329 ≤ binary) (hparts : binary ≤ other + spare)
    (hother : other ≤ 322) (hspare : spare ≤ 3000) : False := by
  omega

theorem rank_six_terminal {binary low secondary : Nat}
    (hmin : 3329 ≤ binary) (hparts : binary ≤ low + 14 + secondary)
    (hlow : low ≤ 1468) (hsec : secondary ≤ 1548) : False := by
  omega

theorem rank_six_cofactor_budget {dF dP dX bF bP bX : Nat}
    (hsum : dF+dP+dX ≤ 1477) (hF : bF ≤ dF+22)
    (hP : bP ≤ dP+26) (hX : bX ≤ dX+23) : bF+bP+bX ≤ 1548 := by
  omega

#print axioms rank_five_terminal
#print axioms rank_six_terminal
#print axioms rank_six_cofactor_budget
end E1052LowRankCardinality
