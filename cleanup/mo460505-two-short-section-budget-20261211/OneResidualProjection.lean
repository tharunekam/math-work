import Mathlib

namespace MO460505.OneResidualProjection

/-- The nonmixed chart, or the mixed weight-two chart, has one positive short. -/
theorem one_short_capacity (n cap : ℤ)
    (hc : cap ≤ 5) (h : 3*n ≤ cap) : n ≤ 1 := by omega

/-- In a mixed chart with two positive shorts, the (2,2) class consumes
both ordinary incidences of the mixed short and two of the other short. -/
theorem two_short_capacity (n31 n4 n22 : ℤ)
    (h31 : 0 ≤ n31) (h4 : 0 ≤ n4) (h22 : 0 ≤ n22)
    (hm : 2*n22 ≤ 2)
    (hr : 3*n31 + 4*n4 + 2*n22 ≤ 4) :
    n31+n4+n22 ≤ 1 := by omega

/-- Equal-projection pair bound with at most one exceptional class. -/
theorem pair_bound (n1 n2 n3 n4 n5 D : ℤ)
    (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) (h3 : 0 ≤ n3)
    (h4 : 0 ≤ n4) (h5 : 0 ≤ n5)
    (hm : n1+2*n2+3*n3+4*n4+5*n5 = 45)
    (he : n4+n5 ≤ 1)
    (hd : D = n2+3*n3+6*n4+10*n5) :
    D ≤ 50 ∧ 15 ≤ n1+n2+n3+n4+n5 := by omega

theorem pair_bound_nonmixed (n1 n2 n3 n4 D : ℤ)
    (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) (h3 : 0 ≤ n3)
    (h4 : 0 ≤ n4)
    (hm : n1+2*n2+3*n3+4*n4 = 45)
    (he : n4 ≤ 1)
    (hd : D = n2+3*n3+6*n4) :
    D ≤ 47 ∧ 15 ≤ n1+n2+n3+n4 := by omega

end MO460505.OneResidualProjection

#print axioms MO460505.OneResidualProjection.one_short_capacity
#print axioms MO460505.OneResidualProjection.two_short_capacity
#print axioms MO460505.OneResidualProjection.pair_bound
#print axioms MO460505.OneResidualProjection.pair_bound_nonmixed
