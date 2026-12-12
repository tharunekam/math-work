import Mathlib

namespace Erdos552

open scoped BigOperators

theorem adjusted_main_transfer {ι : Type*} [Fintype ι]
    (B : ι → ι → ℚ) (u y : ι → ℚ)
    (hsym : ∀ i j, B i j = B j i)
    (hu : ∀ i, ∑ j, B i j * u j = 0)
    (hy : ∀ i, ∑ j, B i j * y j = ∑ j, y j)
    (hs : (∑ i, u i) ≠ 0) : (∑ i, y i) = 0 := by
  have hinner : (∑ i, u i * (∑ j, B i j * y j)) =
      ∑ j, y j * (∑ i, B j i * u i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsym i j]
    ring
  simp only [hy, hu, mul_zero, Finset.sum_const_zero] at hinner
  rw [← Finset.sum_mul] at hinner
  exact (mul_eq_zero.mp hinner).resolve_left hs

theorem adjusted_secular_decompose {ι : Type*} [Fintype ι]
    (B : ι → ι → ℚ) (z y : ι → ℚ)
    (hz : ∀ i, ∑ j, B i j * z j = 1)
    (hy : ∀ i, ∑ j, B i j * y j = ∑ j, y j) :
    ∀ i, ∑ j, B i j * (y j - (∑ k, y k) * z j) = 0 := by
  intro i
  have he : ∀ j, B i j * (y j - (∑ k, y k) * z j) =
      B i j * y j - (∑ k, y k) * (B i j * z j) := by
    intro j
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hy i, hz i, mul_one, sub_self]

theorem adjusted_secular_nonresonance {ι : Type*} [Fintype ι]
    (B : ι → ι → ℚ) (z y : ι → ℚ)
    (hz : ∀ i, ∑ j, B i j * z j = 1)
    (hy : ∀ i, ∑ j, B i j * y j = ∑ j, y j)
    (hker : ∀ w : ι → ℚ, (∀ i, ∑ j, B i j * w j = 0) →
      (∑ j, w j) = 0)
    (hmass : (∑ j, z j) ≠ 1) : (∑ j, y j) = 0 := by
  have h0 := hker (fun j => y j - (∑ k, y k) * z j)
    (adjusted_secular_decompose B z y hz hy)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
  have h1 : (∑ j, y j) * (1 - ∑ j, z j) = 0 := by
    rw [mul_sub, mul_one]
    exact h0
  exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr (Ne.symm hmass))

theorem adjusted_secular_resonance {ι : Type*} [Fintype ι]
    (B : ι → ι → ℚ) (z : ι → ℚ)
    (hz : ∀ i, ∑ j, B i j * z j = 1)
    (hmass : (∑ j, z j) = 1) :
    (∀ i, ∑ j, B i j * z j = ∑ j, z j) := by
  intro i
  rw [hz i, hmass]

theorem adjusted_quotient_product (k l x y a b c₁ c₂ : ℤ)
    (hx : x * (k+l-x-y) = b-c₁)
    (hy : y * (k+l-x-y) = a-c₂) :
    a+b = (x+y)*(k+l-x-y)+c₁+c₂ := by
  nlinarith only [hx,hy]

theorem adjusted_quotient_discriminant (k l z n c : ℤ)
    (h : n = z*(k+l-z)+c) :
    (k+l)^2-4*(n-c) = (k+l-2*z)^2 := by
  rw [h]
  ring

theorem adjusted_quotient_capacity (k l z n c : ℤ)
    (h : n = z*(k+l-z)+c) :
    4*(n-c) ≤ (k+l)^2 := by
  nlinarith only [h, sq_nonneg (k+l-2*z)]

theorem adjusted_midband_cross_budget (s z c eta : ℤ)
    (hs : 2 ≤ s) (hc : 0 ≤ c) (heta : eta ≤ 1)
    (he : z*(z-1) = s*s+c-eta) : s+eta ≤ c := by
  have hgap : ∀ k : ℤ, 1 ≤ k → k*(k-1) = s*s+c-eta → s+eta ≤ c := by
    intro k hk h
    by_cases hks : k ≤ s
    · have hp := mul_nonneg (show 0 ≤ s-k by omega)
        (show 0 ≤ s+k-1 by omega)
      nlinarith only [hp,h,hs,hc,heta]
    · have hp := mul_nonneg (show 0 ≤ k-s-1 by omega)
        (show 0 ≤ k+s by omega)
      nlinarith only [hp,h]
  by_cases hz : 1 ≤ z
  · exact hgap z hz he
  · apply hgap (1-z) (by omega)
    nlinarith only [he]

end Erdos552

#print axioms Erdos552.adjusted_main_transfer
#print axioms Erdos552.adjusted_secular_decompose
#print axioms Erdos552.adjusted_secular_nonresonance
#print axioms Erdos552.adjusted_secular_resonance
#print axioms Erdos552.adjusted_quotient_product
#print axioms Erdos552.adjusted_quotient_discriminant
#print axioms Erdos552.adjusted_quotient_capacity
#print axioms Erdos552.adjusted_midband_cross_budget
