import Mathlib

namespace MO460505.ProjectionMoment

theorem label_capacity (ns nt U : ℤ)
    (hs : 37 ≤ 3 * ns) (ht : 49 ≤ 3 * nt)
    (hU : 2 ≤ U) (h : ns + nt + U = 34) :
    13 ≤ ns ∧ 17 ≤ nt ∧ U ≤ 4 := by omega

theorem empty_pure_bounds (ns nt U n3 J Js K : ℤ)
    (hs : 13 ≤ ns) (ht : 17 ≤ nt) (hU : 2 ≤ U)
    (hF : 18 + 2 * U ≤ n3)
    (hJ : ns + nt - 21 ≤ J) (hJs : ns - 6 ≤ Js)
    (hK : n3 - 21 ≤ K) :
    9 ≤ J ∧ 7 ≤ Js ∧ 1 ≤ K := by omega

theorem pair_moment (n1 n2 U e L D : ℤ)
    (hdef : 2 * n1 + n2 = 16 - 3 * U)
    (hpair : 861 + 3 * L + 12 * D =
      3 * (n2 + 6 - 2 * e) + 15 * (n1 + 83 + e) + 36 * (U - 2)) :
    L + 4 * D = 126 + 3 * e + 9 * U + 3 * n1 := by omega

theorem pair_moment_bounds (n1 n2 U e L D : ℤ)
    (hdef : 2 * n1 + n2 = 16 - 3 * U)
    (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2)
    (hU : 2 ≤ U) (hU' : U ≤ 4) (he : 0 ≤ e) (he' : e ≤ 1)
    (hm : L + 4 * D = 126 + 3 * e + 9 * U + 3 * n1) :
    144 ≤ L + 4 * D ∧ L + 4 * D ≤ 171 := by omega

theorem mixed_hyperplane (q h : ℤ)
    (hi : 364 + 3 * (21 + q) = 4 * 109 + 9 * h) :
    q = 3 + 3 * h ∧ q % 3 = 0 ∧ (40 - q) % 3 = 1 := by omega

theorem line_disjoint (a b c : ℤ)
    (h : a + 4 * b = 3 * c) :
    (a + b) % 3 = 0 ∧ (42 - (a + b)) % 3 = 0 := by omega

end MO460505.ProjectionMoment

#print axioms MO460505.ProjectionMoment.label_capacity
#print axioms MO460505.ProjectionMoment.empty_pure_bounds
#print axioms MO460505.ProjectionMoment.pair_moment
#print axioms MO460505.ProjectionMoment.pair_moment_bounds
#print axioms MO460505.ProjectionMoment.mixed_hyperplane
#print axioms MO460505.ProjectionMoment.line_disjoint
