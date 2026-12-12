import Mathlib

namespace MO460505.CommonHostDivisibility

theorem defect_totals (a q n D E F : ℤ)
    (hD : D = 3*n - 12*a + q) (hE : E = 87-q) (hF : F = D+E) :
    F = 3*n - 12*a + 87 ∧ F % 3 = 0 := by omega

theorem pointwise_cost (e g : ℤ)
    (he : 0 ≤ e) (hg : 1 ≤ g ∧ g ≤ 2)
    (h : (e+g) % 3 = 0) : 3-g ≤ e := by omega

theorem both_small_pointwise (e gs gt : ℤ)
    (hs : 0 ≤ gs ∧ gs ≤ 2) (ht : 0 ≤ gt ∧ gt ≤ 2)
    (hd : gs = 0 ∨ gt = 0)
    (hms : (e+gs) % 3 = 0) (hmt : (e+gt) % 3 = 0) :
    gs = 0 ∧ gt = 0 ∧ e % 3 = 0 := by omega

theorem saturation_counts (ns nt Ds Dt : ℤ)
    (hs : Ds = 3*ns-33) (ht : Dt = 3*nt-45)
    (hss : Ds = 0 ∨ 9 ≤ Ds) (htt : Dt = 0 ∨ 9 ≤ Dt) :
    (ns = 11 ∨ 14 ≤ ns) ∧ (nt = 15 ∨ 18 ≤ nt) := by omega

theorem q86_small_mass (F D x y : ℤ)
    (hF : F = D+1) (hD : D = 2*x+y)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : x+2*y ≤ 1) (hm : F % 3 = 0) :
    F = 3 ∧ x = 1 ∧ y = 0 := by omega

end MO460505.CommonHostDivisibility

#print axioms MO460505.CommonHostDivisibility.defect_totals
#print axioms MO460505.CommonHostDivisibility.pointwise_cost
#print axioms MO460505.CommonHostDivisibility.both_small_pointwise
#print axioms MO460505.CommonHostDivisibility.saturation_counts
#print axioms MO460505.CommonHostDivisibility.q86_small_mass
