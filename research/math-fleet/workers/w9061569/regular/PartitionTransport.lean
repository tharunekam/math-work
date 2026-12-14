import Mathlib

namespace Erdos552

theorem partition_projection_gap (l u h z : ℝ)
    (hl : l ≤ h) (hu : h ≤ u) :
    0 ≤ (min u (max l z)-z)*(h-min u (max l z)) := by
  by_cases hz : z ≤ l
  · rw [max_eq_left hz, min_eq_right (le_trans hl hu)]
    exact mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hl)
  · have hz' : l ≤ z := le_of_not_ge hz
    rw [max_eq_right hz']
    by_cases hzu : u ≤ z
    · rw [min_eq_left hzu]
      have hp := mul_nonneg (sub_nonneg.mpr hzu) (sub_nonneg.mpr hu)
      nlinarith only [hp]
    · rw [min_eq_right (le_of_not_ge hzu)]
      simp

theorem partition_three_row_cauchy
    (h₁ h₂ h₃ p₁ p₂ p₃ z₁ z₂ z₃ : ℝ)
    (g₁ : 0 ≤ (p₁-z₁)*(h₁-p₁))
    (g₂ : 0 ≤ (p₂-z₂)*(h₂-p₂))
    (g₃ : 0 ≤ (p₃-z₃)*(h₃-p₃)) :
    (p₁-z₁)^2+(p₂-z₂)^2+(p₃-z₃)^2+
      (h₁+h₂+h₃-p₁-p₂-p₃)^2/3 ≤
      (h₁-z₁)^2+(h₂-z₂)^2+(h₃-z₃)^2 := by
  nlinarith only [g₁,g₂,g₃,
    sq_nonneg ((h₁-p₁)-(h₂-p₂)),
    sq_nonneg ((h₁-p₁)-(h₃-p₃)),
    sq_nonneg ((h₂-p₂)-(h₃-p₃))]

theorem partition_shifted_projection
    (h₁ h₂ h₃ p₁ p₂ p₃ z₁ z₂ z₃ s : ℝ)
    (hs : h₁+h₂+h₃ = p₁+p₂+p₃)
    (g₁ : 0 ≤ (p₁-z₁-s)*(h₁-p₁))
    (g₂ : 0 ≤ (p₂-z₂-s)*(h₂-p₂))
    (g₃ : 0 ≤ (p₃-z₃-s)*(h₃-p₃)) :
    (p₁-z₁)^2+(p₂-z₂)^2+(p₃-z₃)^2+
      (h₁-p₁)^2+(h₂-p₂)^2+(h₃-p₃)^2 ≤
      (h₁-z₁)^2+(h₂-z₂)^2+(h₃-z₃)^2 := by
  have hm := congrArg (fun x : ℝ => s*x) hs
  dsimp at hm
  nlinarith only [g₁,g₂,g₃,hm]

theorem partition_three_transport_row
    (x₁ x₂ x₃ y₁ y₂ y₃ p₁ p₂ p₃ z₁ z₂ z₃ H : ℝ)
    (hs : x₁+y₁+x₂+y₂+x₃+y₃ = H)
    (g₁ : 0 ≤ (p₁-z₁)*(x₁+y₁-p₁))
    (g₂ : 0 ≤ (p₂-z₂)*(x₂+y₂-p₂))
    (g₃ : 0 ≤ (p₃-z₃)*(x₃+y₃-p₃)) :
    2*z₁*(x₁+y₁)+2*z₂*(x₂+y₂)+2*z₃*(x₃+y₃)
      -z₁^2-z₂^2-z₃^2+(p₁-z₁)^2+(p₂-z₂)^2+(p₃-z₃)^2
      +(H-p₁-p₂-p₃)^2/3
      -(x₁-y₁)^2-(x₂-y₂)^2-(x₃-y₃)^2
      ≤ 4*(x₁*y₁+x₂*y₂+x₃*y₃) := by
  have hh := partition_three_row_cauchy (x₁+y₁) (x₂+y₂) (x₃+y₃)
    p₁ p₂ p₃ z₁ z₂ z₃ g₁ g₂ g₃
  have he : (x₁+y₁+(x₂+y₂)+(x₃+y₃)-p₁-p₂-p₃)^2 =
      (H-p₁-p₂-p₃)^2 := by
    congr 1
    linarith only [hs]
  rw [he] at hh
  nlinarith only [hh]

theorem partition_three_row_sum {ι : Type*} (s : Finset ι)
    (h₁ h₂ h₃ p₁ p₂ p₃ z₁ z₂ z₃ : ι → ℝ)
    (g₁ : ∀ i ∈ s, 0 ≤ (p₁ i-z₁ i)*(h₁ i-p₁ i))
    (g₂ : ∀ i ∈ s, 0 ≤ (p₂ i-z₂ i)*(h₂ i-p₂ i))
    (g₃ : ∀ i ∈ s, 0 ≤ (p₃ i-z₃ i)*(h₃ i-p₃ i)) :
    (∑ i ∈ s, ((p₁ i-z₁ i)^2+(p₂ i-z₂ i)^2+(p₃ i-z₃ i)^2+
      (h₁ i+h₂ i+h₃ i-p₁ i-p₂ i-p₃ i)^2/3)) ≤
      ∑ i ∈ s, ((h₁ i-z₁ i)^2+(h₂ i-z₂ i)^2+(h₃ i-z₃ i)^2) := by
  exact Finset.sum_le_sum (fun i hi => partition_three_row_cauchy
    (h₁ i) (h₂ i) (h₃ i) (p₁ i) (p₂ i) (p₃ i) (z₁ i) (z₂ i) (z₃ i)
    (g₁ i hi) (g₂ i hi) (g₃ i hi))

theorem partition_transport_separation :
    (577/9 : ℝ)-(14/9)/6=1724/27 ∧
    (577/9 : ℝ)-(43/18)/6=6881/108 ∧
    (6881/108 : ℝ)<1724/27 ∧ (1724/27 : ℝ)<64 := by norm_num

end Erdos552

#print axioms Erdos552.partition_projection_gap
#print axioms Erdos552.partition_three_row_cauchy
#print axioms Erdos552.partition_shifted_projection
#print axioms Erdos552.partition_three_transport_row
#print axioms Erdos552.partition_three_row_sum
#print axioms Erdos552.partition_transport_separation
