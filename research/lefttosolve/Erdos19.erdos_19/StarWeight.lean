import Mathlib

namespace W64.PairPalette

open Finset

/-- If every eligible color occurs on at most as many edges as the size
of each incident edge's list, there are at least as many colors as edges.
Each edge distributes a unit equally among its colors. -/
theorem list_incidence_count {E C : Type*} [DecidableEq C]
    (P : Finset E) (palette : Finset C) (L : E → Finset C)
    (positive : ∀ e ∈ P, (L e).Nonempty) (within : ∀ e ∈ P, L e ⊆ palette)
    (cap : ∀ e ∈ P, ∀ k ∈ L e, (P.filter fun f => k ∈ L f).card ≤ (L e).card) :
    P.card ≤ palette.card := by
  classical
  let w (e : E) : ℚ := 1 / ((L e).card : ℚ)
  let F (k : C) := P.filter fun e => k ∈ L e
  have normalized (T : Finset E) (pos : T.Nonempty) :
      (∑ _e ∈ T, (1 / (T.card : ℚ))) = 1 := by
    have hp : (0 : ℚ) < (T.card : ℚ) := by exact_mod_cast card_pos.mpr pos
    simp [nsmul_eq_mul, div_eq_mul_inv, ne_of_gt hp]
  have perColor (k : C) : (∑ e ∈ F k, w e) ≤ 1 := by
    by_cases pos : (F k).Nonempty
    · have hp : (0 : ℚ) < ((F k).card : ℚ) := by exact_mod_cast card_pos.mpr pos
      calc
        _ ≤ ∑ _e ∈ F k, (1 / ((F k).card : ℚ)) := by
          apply sum_le_sum
          intro e he
          obtain ⟨ep, ek⟩ := mem_filter.mp he
          have bound : (F k).card ≤ (L e).card := cap e ep k ek
          exact one_div_le_one_div_of_le hp (by exact_mod_cast bound)
        _ = _ := normalized (F k) pos
    · simp [not_nonempty_iff_eq_empty.mp pos]
  have perEdge (e) (he : e ∈ P) :
      (∑ k ∈ palette, if k ∈ L e then w e else 0) = 1 := by
    rw [← sum_filter]
    have heq : palette.filter (· ∈ L e) = L e := by
      ext k
      exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨within e he h, h⟩⟩
    rw [heq]
    have hp : (0 : ℚ) < ((L e).card : ℚ) := by exact_mod_cast card_pos.mpr (positive e he)
    simp [w, nsmul_eq_mul, div_eq_mul_inv, ne_of_gt hp]
  have count : (P.card : ℚ) ≤ (palette.card : ℚ) := calc
    _ = ∑ _e ∈ P, (1 : ℚ) := by simp
    _ = ∑ e ∈ P, ∑ k ∈ palette, (if k ∈ L e then w e else 0) :=
      sum_congr rfl fun e he => (perEdge e he).symm
    _ = ∑ k ∈ palette, ∑ e ∈ F k, w e := by
      rw [sum_comm]
      simp only [F, sum_filter]
    _ ≤ ∑ _k ∈ palette, (1 : ℚ) := sum_le_sum (fun k _ => perColor k)
    _ = _ := by simp
  exact_mod_cast count

end W64.PairPalette
