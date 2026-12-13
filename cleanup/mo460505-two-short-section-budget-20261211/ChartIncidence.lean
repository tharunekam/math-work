import Mathlib

namespace MO460505.ChartIncidence

theorem mixed_identity (W δ hs ht q R0 : ℤ)
    (h : hs + ht = 2 + 3 * W - 2 * δ)
    (hu : 110 - R0 = 3 * (hs + ht) - q + 2 * δ) :
    q = 9 * W - 104 - 4 * δ + R0 := by omega

theorem pair_no_common (a b q : ℤ)
    (hab : a + b = 21) (hle : a ≤ b) (hb : b ≤ 12)
    (hq : 85 ≤ q) (hcap : q ≤ 3 * (1 + 3 * a)) :
    a = 10 ∧ b = 11 := by omega

theorem saturated_pair (q : ℤ)
    (hlo : 81 ≤ q) (hhi : q ≤ 3 * (1 + 3 * 9 - 1)) : q = 81 := by omega

theorem neither_bound (δ q n U ell : ℤ)
    (hq : 85 - 4 * δ ≤ q) (hchart : n + q + U + δ = 121)
    (hell : ell = 260 - 8 * δ - 2 * q) (hcap : ell ≤ 3 * n) :
    U ≤ 6 + 3 * δ := by omega

theorem full_chart_bound (δ q n U ell F : ℤ)
    (hchart : n + q + U + δ = 121)
    (hell : ell = 260 - 8 * δ - 2 * q) (hcap : ell ≤ 2 * n + F) :
    18 - 6 * δ + 2 * U ≤ F := by omega

theorem empty_chart_bound (δ q n ell J : ℤ)
    (hq : 85 - 4 * δ ≤ q) (hell : ell = 260 - 8 * δ - 2 * q)
    (hcap : ell ≤ 3 * n) (hJ : n - (110 - 2 * δ - q) ≤ J) :
    5 - 2 * δ ≤ J := by omega

end MO460505.ChartIncidence

#print axioms MO460505.ChartIncidence.mixed_identity
#print axioms MO460505.ChartIncidence.pair_no_common
#print axioms MO460505.ChartIncidence.saturated_pair
#print axioms MO460505.ChartIncidence.neither_bound
#print axioms MO460505.ChartIncidence.full_chart_bound
#print axioms MO460505.ChartIncidence.empty_chart_bound
