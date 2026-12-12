import Mathlib

namespace MO460505.DivisibleDeficits

theorem outside_mass_bound (D x : ℤ)
    (h : x ≤ D) (hm : x % 3 = 0) :
    x ≤ 3 * (D / 3) := by omega

theorem deficit_minimum (D : ℤ) (hD : 0 ≤ D) (hm : D % 3 = 2)
    (hc : 81 * D ≤ 121 * 3 * (D / 3)) :
    8 ≤ D := by omega

theorem label_minima (ns nt Ds Dt : ℤ)
    (hs : Ds = 3 * ns - 37) (ht : Dt = 3 * nt - 49)
    (hDs : 8 ≤ Ds) (hDt : 8 ≤ Dt) :
    15 ≤ ns ∧ 19 ≤ nt := by omega

theorem no_common_weight21 (ns nt U : ℤ)
    (h : ns + nt + U = 34) (hU : 2 ≤ U)
    (hs : 0 ≤ 3 * ns - 37) (ht : 0 ≤ 3 * nt - 49)
    (hcs : 81 * (3 * ns - 37) ≤ 121 * 3 * ((3 * ns - 37) / 3))
    (hct : 81 * (3 * nt - 49) ≤ 121 * 3 * ((3 * nt - 49) / 3)) :
    False := by
  have hs' := deficit_minimum (3 * ns - 37) hs (by omega) hcs
  have ht' := deficit_minimum (3 * nt - 49) ht (by omega) hct
  omega

end MO460505.DivisibleDeficits

#print axioms MO460505.DivisibleDeficits.outside_mass_bound
#print axioms MO460505.DivisibleDeficits.deficit_minimum
#print axioms MO460505.DivisibleDeficits.label_minima
#print axioms MO460505.DivisibleDeficits.no_common_weight21
