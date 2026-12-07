import Mathlib

namespace FleetHelpers.ExcessPairHinge

theorem normalized_hinge (x y t : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1)
    (hy : 0 ≤ y) (hY : y ≤ 1) (ht : 0 ≤ t) (hT : t ≤ 1) :
    min (x * (1 - t)) (t * (1 - x)) * min (y * (1 - t)) (t * (1 - y))
      ≤ t * (1 - t) * (min x y - x * y) := by
  have hny : 0 ≤ min (y * (1 - t)) (t * (1 - y)) :=
    le_min (mul_nonneg hy (sub_nonneg.mpr hT)) (mul_nonneg ht (sub_nonneg.mpr hY))
  by_cases hxy : x ≤ y
  · rw [min_eq_left hxy]
    calc
      _ ≤ (x * (1 - t)) * (t * (1 - y)) :=
        mul_le_mul (min_le_left _ _) (min_le_right _ _) hny (mul_nonneg hx (sub_nonneg.mpr hT))
      _ = _ := by ring
  · rw [min_eq_right (le_of_not_ge hxy)]
    calc
      _ ≤ (t * (1 - x)) * (y * (1 - t)) :=
        mul_le_mul (min_le_right _ _) (min_le_left _ _) hny (mul_nonneg ht (sub_nonneg.mpr hX))
      _ = _ := by ring

theorem product_bridge (x y : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1)
    (hy : 0 ≤ y) (hY : y ≤ 1) :
    x * y + (x * (1 - x)) * (y * (1 - y)) ≤ min x y := by
  have hu : x * (1 - y) ≤ 1 := calc
    _ ≤ x * 1 := mul_le_mul_of_nonneg_left (by linarith) hx
    _ ≤ 1 := by simpa using hX
  have hv : (1 - x) * y ≤ 1 := calc
    _ ≤ 1 * y := mul_le_mul_of_nonneg_right (by linarith) hy
    _ ≤ 1 := by simpa using hY
  have h1 := mul_le_mul_of_nonneg_left hv (mul_nonneg hx (sub_nonneg.mpr hY))
  have h2 := mul_le_mul_of_nonneg_right hu (mul_nonneg (sub_nonneg.mpr hX) hy)
  apply le_min <;> nlinarith only [h1, h2]

open scoped BigOperators

theorem weighted_pair_bridge {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (p x : ι → ℝ) (q y : κ → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ j ∈ T, 0 ≤ q j)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ j ∈ T, 0 ≤ y j ∧ y j ≤ 1) :
    (∑ i ∈ S, p i * x i) * (∑ j ∈ T, q j * y j) +
      (∑ i ∈ S, p i * (x i * (1-x i))) * (∑ j ∈ T, q j * (y j * (1-y j))) ≤
      ∑ i ∈ S, ∑ j ∈ T, (p i * q j) * min (x i) (y j) := by
  classical
  have prod (f : ι → ℝ) (g : κ → ℝ) :
      (∑ i ∈ S, f i) * (∑ j ∈ T, g j) = ∑ i ∈ S, ∑ j ∈ T, f i * g j := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [prod (fun i => p i * x i) (fun j => q j * y j),
      prod (fun i => p i * (x i * (1-x i))) (fun j => q j * (y j * (1-y j))),
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hb := product_bridge (x i) (y j) (hx i hi).1 (hx i hi).2 (hy j hj).1 (hy j hj).2
  calc
    _ = (p i * q j) * (x i * y j + (x i * (1-x i)) * (y j * (1-y j))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (mul_nonneg (hp i hi) (hq j hj))

end FleetHelpers.ExcessPairHinge
