import Mathlib

namespace FleetHelpers.OccupancyAllOrderMoment

private theorem adjacent_gap_nonneg (h a : ℕ) :
    0 ≤ ((h : ℚ) - (a : ℚ)) * ((h : ℚ) - (a : ℚ) - 1) := by
  by_cases ha : h ≤ a
  · have hq : (h : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hq) (by linarith)
  · have hn : a + 1 ≤ h := by omega
    have hq : (a : ℚ) + 1 ≤ (h : ℚ) := by exact_mod_cast hn
    exact mul_nonneg (by linarith) (by linarith)

def pairProduct (s : Finset ℕ) (h : ℕ) : ℚ :=
  ∏ a ∈ s, ((h : ℚ) - (a : ℚ)) * ((h : ℚ) - (a : ℚ) - 1)

/-- Any number of adjacent-pair factors has nonnegative product at an integer. -/
theorem pair_product_nonneg (s : Finset ℕ) (h : ℕ) :
    0 ≤ pairProduct s h := by
  unfold pairProduct
  exact Finset.prod_nonneg (fun a _ => adjacent_gap_nonneg h a)

/-- Odd node counts: adjoining the left or right endpoint fixes the sign. -/
theorem odd_grid_signs (s : Finset ℕ) (h D : ℕ)
    (hh : 1 ≤ h) (hD : h ≤ D) :
    0 ≤ ((h : ℚ) - 1) * pairProduct s h ∧
    ((h : ℚ) - (D : ℚ)) * pairProduct s h ≤ 0 := by
  have hq : (1 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
  have hdq : (h : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
  exact ⟨mul_nonneg (sub_nonneg.mpr hq) (pair_product_nonneg s h),
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdq) (pair_product_nonneg s h)⟩

/-- Even node counts: adjoining both endpoints reverses the grid sign. -/
theorem even_grid_signs (s : Finset ℕ) (h D : ℕ)
    (hh : 1 ≤ h) (hD : h ≤ D) :
    ((h : ℚ) - 1) * ((h : ℚ) - (D : ℚ)) * pairProduct s h ≤ 0 ∧
    0 ≤ pairProduct s h := by
  have hq : (1 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
  have hdq : (h : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
  exact ⟨mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) (sub_nonpos.mpr hdq))
    (pair_product_nonneg s h), pair_product_nonneg s h⟩

private theorem moment_sum_swap (s d : Finset ℕ) (e c : ℕ → ℚ) :
    (∑ h ∈ s, e h * (∑ j ∈ d, c j * (h : ℚ) ^ j)) =
    ∑ j ∈ d, c j * (∑ h ∈ s, e h * (h : ℚ) ^ j) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro h _
  ring

/-- Equal moments imply equal expectations for every polynomial on those powers. -/
theorem moment_linear_combination (s d : Finset ℕ) (e v c : ℕ → ℚ)
    (hm : ∀ j ∈ d, (∑ h ∈ s, e h * (h : ℚ) ^ j) =
      ∑ h ∈ s, v h * (h : ℚ) ^ j) :
    (∑ h ∈ s, e h * (∑ j ∈ d, c j * (h : ℚ) ^ j)) =
    ∑ h ∈ s, v h * (∑ j ∈ d, c j * (h : ℚ) ^ j) := by
  rw [moment_sum_swap s d e c, moment_sum_swap s d v c]
  exact Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℚ => c j * x) (hm j hj))

/-- A pointwise interpolation bracket transfers to a nonnegative weighted sum. -/
theorem weighted_bracket (s : Finset ℕ) (e l f u : ℕ → ℚ)
    (he : ∀ i ∈ s, 0 ≤ e i)
    (hl : ∀ i ∈ s, l i ≤ f i)
    (hu : ∀ i ∈ s, f i ≤ u i) :
    (∑ i ∈ s, e i * l i) ≤ (∑ i ∈ s, e i * f i) ∧
    (∑ i ∈ s, e i * f i) ≤ (∑ i ∈ s, e i * u i) := by
  exact ⟨Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hl i hi) (he i hi)),
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hu i hi) (he i hi))⟩

end FleetHelpers.OccupancyAllOrderMoment
