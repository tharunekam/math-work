import CubicInverseCore

namespace E138Regularity.Higher

theorem freiman_two_increment_at_origins {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (A : Set G) (F : G → H) (law : IsAddFreimanHom 2 A Set.univ F)
    (a b h : G) (ha : a ∈ A) (hah : a+h ∈ A) (hb : b ∈ A) (hbh : b+h ∈ A) :
    F (a+h)-F a = F (b+h)-F b := by
  have hs := law.map_sum_eq_map_sum
    (s := (a+h) ::ₘ b ::ₘ 0) (t := (b+h) ::ₘ a ::ₘ 0)
    (by
      intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
    (by
      intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
    (by simp) (by simp) (by simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]; abel)
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
    Multiset.sum_zero, add_zero] using hs

theorem small_mark_mass_of_square_root_moment {I : Type*} (T : Finset I)
    (a : I → ℝ) (u : ℝ) (hu : 0 ≤ u) (h : ∀ i ∈ T, 0 ≤ a i ∧ a i ≤ u)
    (cap : ∑ i ∈ T, a i ≤ 1) : ∑ i ∈ T, (a i)^2 ≤ u := by
  calc
    ∑ i ∈ T, (a i)^2 ≤ ∑ i ∈ T, u*a i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h i hi).2 (h i hi).1
    _ = u * ∑ i ∈ T, a i := (Finset.mul_sum ..).symm
    _ ≤ u := by simpa using mul_le_mul_of_nonneg_left cap hu

end E138Regularity.Higher
