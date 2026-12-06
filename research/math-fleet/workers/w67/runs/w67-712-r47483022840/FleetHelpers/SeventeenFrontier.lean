import Mathlib

namespace FleetHelpers.SeventeenFrontier

theorem small_hole_support {e a : ℕ} (cap : e ≤ 333) (tangent : e+5*a ≤ 800)
    (at332 : e = 332 → a ≤ 91) (at333 : e = 333 → a ≤ 90) :
    3*e+2*a ≤ 1179 := by omega

theorem exclude_403_104 {e a : Fin 17 → ℕ}
    (ordinary : ∑ i, e i = 14*403) (arcs : ∑ i, a i = 15*104)
    (cuts : ∀ i, 3*e i+2*a i ≤ 1179) : False := by
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cuts i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ordinary, arcs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  omega

theorem remaining_pairs {E A : ℕ} (upper : E ≤ 405) (tangent : E+6*A ≤ 1037)
    (lo : 910 ≤ 2*E+A) (hi : 2*E+A ≤ 911) (ex403 : E=403 → A<104)
    (ex405 : E=405 → A≤96) : E=404 ∧ (A=102 ∨ A=103) := by omega

theorem support_of_ex333_91 {e a : ℕ} (cap : e ≤ 335) (tangent : e+5*a ≤ 800)
    (at332 : e = 332 → a ≤ 91) (at333 : e = 333 → a ≤ 90)
    (at334 : e = 334 → a ≤ 89) (at335 : e = 335 → a ≤ 85) :
    4*e+3*a ≤ 1603 := by omega

end FleetHelpers.SeventeenFrontier
