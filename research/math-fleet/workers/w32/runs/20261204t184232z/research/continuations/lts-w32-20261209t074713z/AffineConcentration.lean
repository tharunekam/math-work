import Mathlib

namespace Fleet661

open scoped BigOperators

/-- Binary coarsening of a pair of probability histograms. -/
theorem affine_histogram_binary_bound (x y : ℝ)
    (hx : 1/2 ≤ x) (hy : y ≤ 1/2) :
    x*y+(1-x)*(1-y) ≤ 1/2 := by
  have h := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  nlinarith only [h]

/-- A diagonal agreement bounded by a binary coarsening forces the common mode. -/
theorem affine_histogram_common_mode (x y E : ℝ)
    (hx : 1/2 < x) (hE : 1/2 < E)
    (h : E ≤ x*y+(1-x)*(1-y)) : 1/2 < y := by
  by_contra hy
  have hb := affine_histogram_binary_bound x y hx.le (le_of_not_gt hy)
  linarith only [h, hE, hb]

/-- Rearranged algebraic packing bound for a high-mass affine cell. -/
theorem affine_histogram_packing (m r : ℝ)
    (hr : 0 ≤ r)
    (h : m^2 ≤ (1+2*r)^2) : m ≤ 1+2*r := by
  by_contra hn
  have ht : 1+2*r < m := lt_of_not_ge hn
  have hp : 0 < m+(1+2*r) := by linarith
  have hmul := mul_pos (sub_pos.mpr ht) hp
  nlinarith only [hmul, h]

/-- Coarsening an actual finite diagonal agreement to a single residue versus its complement. -/
theorem affine_histogram_coarsening {α : Type*} (s : Finset α)
    (x y : α → ℝ) (r : α) (hr : r ∈ s)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hxs : ∑ i ∈ s, x i = 1) (hys : ∑ i ∈ s, y i = 1) :
    (∑ i ∈ s, x i * y i) ≤ x r * y r + (1-x r)*(1-y r) := by
  classical
  have hxe : (∑ i ∈ s.erase r, x i) = 1-x r := by
    have ht := Finset.sum_erase_add s x hr
    linarith only [ht, hxs]
  have hye : (∑ i ∈ s.erase r, y i) = 1-y r := by
    have ht := Finset.sum_erase_add s y hr
    linarith only [ht, hys]
  have ht : (∑ i ∈ s.erase r, x i*y i) ≤ (1-x r)*(1-y r) := by
    calc
      (∑ i ∈ s.erase r, x i*y i) ≤
          ∑ i ∈ s.erase r, x i*(∑ j ∈ s.erase r, y j) := by
        apply Finset.sum_le_sum
        intro i hi
        have hle : y i ≤ ∑ j ∈ s.erase r, y j :=
          Finset.single_le_sum (fun j hj => hy j (Finset.mem_erase.mp hj).2) hi
        exact mul_le_mul_of_nonneg_left hle (hx i (Finset.mem_erase.mp hi).2)
      _ = (1-x r)*(1-y r) := by rw [← Finset.sum_mul, hxe, hye]
  have hsplit := Finset.sum_erase_add s (fun i => x i*y i) hr
  linarith only [hsplit, ht]

/-- Above one half, the maximal x-residue has mass at least the agreement on both sides. -/
theorem affine_histogram_concentration {α : Type*} (s : Finset α)
    (x y : α → ℝ) (r : α) (hr : r ∈ s)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hxs : ∑ i ∈ s, x i = 1) (hys : ∑ i ∈ s, y i = 1)
    (hmax : ∀ i ∈ s, x i ≤ x r)
    (hE : 1/2 < ∑ i ∈ s, x i*y i) :
    (∑ i ∈ s, x i*y i) ≤ x r ∧ (∑ i ∈ s, x i*y i) ≤ y r := by
  classical
  have hEx : (∑ i ∈ s, x i*y i) ≤ x r := by
    calc
      (∑ i ∈ s, x i*y i) ≤ ∑ i ∈ s, x r*y i := by
        exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hmax i hi) (hy i hi)
      _ = x r := by rw [← Finset.mul_sum, hys, mul_one]
  have hxr : 1/2 < x r := lt_of_lt_of_le hE hEx
  have hyr : 1/2 < y r :=
    affine_histogram_common_mode (x r) (y r) _ hxr hE
      (affine_histogram_coarsening s x y r hr hx hy hxs hys)
  have hmaxY : ∀ i ∈ s, y i ≤ y r := by
    intro i hi
    by_cases he : i = r
    · subst i
      exact le_rfl
    · have hie : i ∈ s.erase r := Finset.mem_erase.mpr ⟨he, hi⟩
      have hle : y i ≤ ∑ j ∈ s.erase r, y j :=
        Finset.single_le_sum (fun j hj => hy j (Finset.mem_erase.mp hj).2) hie
      have hsplit := Finset.sum_erase_add s y hr
      linarith only [hle, hsplit, hys, hyr]
  refine ⟨hEx, ?_⟩
  calc
    (∑ i ∈ s, x i*y i) ≤ ∑ i ∈ s, x i*y r := by
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmaxY i hi) (hx i hi)
    _ = y r := by rw [← Finset.sum_mul, hxs, one_mul]

end Fleet661
