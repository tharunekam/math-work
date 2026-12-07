import Init.Omega

namespace MO460505.EighteenBounds

theorem repeated_maximum_budget (miss triple quadruple : Nat)
    (h : 16 + 4*miss + 4*triple + 12*quadruple ≤ 20) :
    quadruple = 0 ∧ miss + triple ≤ 1 := by omega

theorem four_affine_two_flat_fibres (a b c d : Nat)
    (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : d ≤ 4) :
    a+b+c+d ≠ 18 := by omega

theorem exterior_rank_six_impossible (t planes incidences signedPairs : Nat)
    (hcount : planes = t+3)
    (hfull : 6 ≤ signedPairs) (hinternal : signedPairs ≤ planes)
    (hneighbours : 5*(t+3) ≤ 2*incidences)
    (hpairs : incidences ≤ planes+10)
    (hweighted : incidences ≤ 2*signedPairs + 5*(planes-signedPairs)) : False := by omega

theorem interior_rank_six_limit (t nonpivot pivot incidences : Nat)
    (hcount : nonpivot + pivot = t+7)
    (hneighbours : 5*(t+3) ≤ 2*incidences)
    (hpairs : incidences ≤ nonpivot+10) :
    3*t+2*pivot ≤ 19 := by omega

end MO460505.EighteenBounds
