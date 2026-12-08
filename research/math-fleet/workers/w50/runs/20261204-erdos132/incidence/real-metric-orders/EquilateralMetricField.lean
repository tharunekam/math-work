import Mathlib

namespace Erdos132.EquilateralMetricField

theorem coordinates_mem (F : Subfield ℝ) (x y r : ℝ) (hr : r ^ 2 = 3)
    (h₀ : x ^ 2 + y ^ 2 ∈ F)
    (h₁ : (x - 1) ^ 2 + y ^ 2 ∈ F)
    (hω : (x - 1 / 2) ^ 2 + (y - r / 2) ^ 2 ∈ F) :
    x ∈ F ∧ y / r ∈ F := by
  have htwo : (2 : ℝ) ∈ F := by
    convert F.add_mem F.one_mem F.one_mem using 1 <;> norm_num
  have hthree : (3 : ℝ) ∈ F := by
    convert F.add_mem htwo F.one_mem using 1 <;> norm_num
  have hxid : x = (x ^ 2 + y ^ 2 - ((x - 1) ^ 2 + y ^ 2) + 1) / 2 := by
    ring
  have hx : x ∈ F := by
    rw [hxid]
    exact F.div_mem (F.add_mem (F.sub_mem h₀ h₁) F.one_mem) htwo
  have hyid : r * y = x ^ 2 + y ^ 2 + 1 -
      ((x - 1 / 2) ^ 2 + (y - r / 2) ^ 2) - x := by
    linear_combination (1 / 4 : ℝ) * hr
  have hry : r * y ∈ F := by
    rw [hyid]
    exact F.sub_mem (F.sub_mem (F.add_mem h₀ F.one_mem) hω) hx
  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz] at hr
    norm_num at hr
  have hdiv : y / r = (r * y) / 3 := by
    apply (div_eq_iff hr0).2
    linear_combination -(y / 3) * hr
  refine ⟨hx, ?_⟩
  rw [hdiv]
  exact F.div_mem hry hthree

theorem coordinates_of_normSq (F : Subfield ℝ) (z : ℂ) (r : ℝ)
    (hr : r ^ 2 = 3) (h₀ : Complex.normSq z ∈ F)
    (h₁ : Complex.normSq (z - 1) ∈ F)
    (hω : Complex.normSq (z - (⟨1 / 2, r / 2⟩ : ℂ)) ∈ F) :
    z.re ∈ F ∧ z.im / r ∈ F := by
  apply coordinates_mem F z.re z.im r hr
  · simpa [Complex.normSq_apply, pow_two] using h₀
  · simpa [Complex.normSq_apply, pow_two] using h₁
  · simpa [Complex.normSq_apply, pow_two] using hω

#print axioms coordinates_mem
#print axioms coordinates_of_normSq

end Erdos132.EquilateralMetricField
