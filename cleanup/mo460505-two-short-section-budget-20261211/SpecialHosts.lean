import Mathlib

namespace MO460505.SpecialHosts

theorem mixed_saturation (q R0 d1 d2 D : ℤ)
    (hq : q ≤ 87) (hR : R0 = q - 85)
    (h1 : 1 ≤ d1) (h2 : 1 ≤ d2)
    (hD0 : 0 ≤ D) (hD : d1 + d2 - R0 ≤ D)
    (hw : 2 * D ≤ 87 - q) :
    q = 87 ∧ R0 = 2 ∧ d1 = 1 ∧ d2 = 1 ∧ D = 0 := by omega

theorem neither_bounds (q U d1 d2 : ℤ)
    (hq : q = 87) (h1 : d1 = 1) (h2 : d2 = 1)
    (hlo : d1 + d2 ≤ U) (hhi : 3 * U ≤ 103 - q) :
    2 ≤ U ∧ U ≤ 5 := by omega

theorem full_pure_bound (U F : ℤ)
    (hU : 2 ≤ U) (hF : 18 + 2 * U ≤ F) :
    22 ≤ F := by omega

theorem mixed_exceptional_count (E N z : ℤ)
    (hE : E = 44) (hz : z = 2)
    (hN : 4 * E = N + z) :
    N = 174 := by omega

end MO460505.SpecialHosts

#print axioms MO460505.SpecialHosts.mixed_saturation
#print axioms MO460505.SpecialHosts.neither_bounds
#print axioms MO460505.SpecialHosts.full_pure_bound
#print axioms MO460505.SpecialHosts.mixed_exceptional_count
