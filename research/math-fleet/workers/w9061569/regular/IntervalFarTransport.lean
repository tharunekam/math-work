import Mathlib

namespace Erdos552

theorem interval_transport_capacity (g b p w : ℝ)
    (hwb : w ≤ b) (hwp : w ≤ p) (hw : 0 ≤ w) (hlo : b+p-g ≤ w) :
    |b-p| ≤ b+p-2*w ∧ b+p-2*w ≤ g-|b+p-g| := by
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · have h : |b+p-g| ≤ g-(b+p-2*w) := by
      rw [abs_le]
      constructor <;> linarith
    linarith

theorem interval_transport_distance (l u h c : ℝ)
    (hl : l ≤ h) (hu : h ≤ u) :
    (max 0 (l-c))^2 + (max 0 (c-u))^2 ≤ (h-c)^2 := by
  by_cases h1 : c ≤ l
  · rw [max_eq_right (sub_nonneg.mpr h1),
      max_eq_left (sub_nonpos.mpr (le_trans h1 (le_trans hl hu)))]
    have hh : 0 ≤ (h-l)*(h+l-2*c) := mul_nonneg (sub_nonneg.mpr hl) (by linarith)
    nlinarith
  · have h1' : l ≤ c := le_of_not_ge h1
    rw [max_eq_left (sub_nonpos.mpr h1')]
    by_cases h2 : u ≤ c
    · rw [max_eq_right (sub_nonneg.mpr h2)]
      have hh : 0 ≤ (u-h)*(2*c-u-h) := mul_nonneg (sub_nonneg.mpr hu) (by linarith)
      nlinarith
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h2))]
      nlinarith [sq_nonneg (h-c)]

theorem interval_transport_pointwise (x y l u c : ℝ)
    (hl : l ≤ x+y) (hu : x+y ≤ u) :
    2*c*(x+y)-c^2 + (max 0 (l-c))^2 + (max 0 (c-u))^2 - (x-y)^2
      ≤ 4*x*y := by
  have hh := interval_transport_distance l u (x+y) c hl hu
  nlinarith only [hh]

theorem interval_transport_sum {ι : Type*} (s : Finset ι)
    (x y l u : ι → ℝ) (c : ℝ)
    (hl : ∀ i ∈ s, l i ≤ x i+y i) (hu : ∀ i ∈ s, x i+y i ≤ u i) :
    (∑ i ∈ s, (2*c*(x i+y i)-c^2 + (max 0 (l i-c))^2 +
       (max 0 (c-u i))^2 - (x i-y i)^2)) ≤ ∑ i ∈ s, 4*x i*y i := by
  exact Finset.sum_le_sum (fun i hi => interval_transport_pointwise
    (x i) (y i) (l i) (u i) c (hl i hi) (hu i hi))

theorem interval_transport_separation :
    (7/40 : ℝ)*(1/2-78/289)^2 + (7/26)*(13/40-78/289)^2
      -(78/289-13/40)^2 = 6517/924800 ∧
    (1127/1280 : ℝ) - (6517/924800)/2 = 810999/924800 ∧
    (810999/924800 : ℝ) < 879/1000 ∧ (879/1000 : ℝ) < 1127/1280 := by
  norm_num

end Erdos552

#print axioms Erdos552.interval_transport_capacity
#print axioms Erdos552.interval_transport_distance
#print axioms Erdos552.interval_transport_pointwise
#print axioms Erdos552.interval_transport_sum
#print axioms Erdos552.interval_transport_separation
