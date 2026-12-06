import FleetHelpers.SeventeenFrontier

namespace FleetHelpers.SeventeenFrontier

theorem exclude_404_103 {e a : Fin 17 → ℕ}
    (ordinary : ∑ i, e i = 14*404) (arcs : ∑ i, a i = 15*103)
    (cuts : ∀ i, 4*e i+3*a i ≤ 1603) : False := by
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cuts i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ordinary, arcs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  omega

theorem only_remaining_pair {E A : ℕ} (upper : E ≤ 405) (tangent : E+6*A ≤ 1037)
    (lo : 910 ≤ 2*E+A) (hi : 2*E+A ≤ 911) (ex403 : E=403 → A<104)
    (ex405 : E=405 → A≤96) (ex404 : E=404 → A<103) : E=404 ∧ A=102 := by
  obtain ⟨e,a⟩ := remaining_pairs upper tangent lo hi ex403 ex405
  omega

theorem rational_excess : (2730/4913 : ℚ) - 5/9 = 5/44217 := by norm_num

end FleetHelpers.SeventeenFrontier
