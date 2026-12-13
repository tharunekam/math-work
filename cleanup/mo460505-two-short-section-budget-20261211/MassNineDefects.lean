import Mathlib

namespace MO460505.MassNineDefects

theorem small_point_cost (e g : ℤ)
    (he : 0 ≤ e ∧ e ≤ 2) (hg : 0 ≤ g ∧ g ≤ 2)
    (h : (e+g) % 3 = 0) : 3*e ≤ 2*(e+g) := by omega

theorem joint_mass_bound (E F : ℤ)
    (h : 3*E ≤ 2*F) (hF : F ≤ 6) : E ≤ 4 := by omega

theorem joint_mass_three (E : ℤ)
    (h : 3*E ≤ 2*3) : E ≤ 2 := by omega

theorem q81_q82_excluded (q F E : ℤ)
    (hq : q = 81 ∨ q = 82) (hE : E = 87-q)
    (hF : F ≤ 6) (h : 3*E ≤ 2*F) : False := by omega

theorem q84_excluded (E F : ℤ)
    (hE : E = 87-84) (hF : F = 3)
    (h : 3*E ≤ 2*F) : False := by omega

end MO460505.MassNineDefects

#print axioms MO460505.MassNineDefects.small_point_cost
#print axioms MO460505.MassNineDefects.joint_mass_bound
#print axioms MO460505.MassNineDefects.joint_mass_three
#print axioms MO460505.MassNineDefects.q81_q82_excluded
#print axioms MO460505.MassNineDefects.q84_excluded
