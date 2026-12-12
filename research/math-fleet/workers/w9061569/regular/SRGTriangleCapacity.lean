import Mathlib

namespace Erdos552

/-- A signed discrepancy partition, separating the selected negative entries. -/
theorem srg_triangle_signed_partition {ι : Type*} (s t : Finset ι)
    (f : ι → ℝ) :
    (∑ i ∈ s, f i) - (∑ i ∈ t, f i) ≤
      (∑ i ∈ s, |f i|) + (∑ i ∈ t, |f i|) := by
  have hs : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, |f i| :=
    Finset.sum_le_sum (fun i _ => le_abs_self (f i))
  have ht : (∑ i ∈ t, -f i) ≤ ∑ i ∈ t, |f i| :=
    Finset.sum_le_sum (fun i _ => neg_le_abs (f i))
  rw [Finset.sum_neg_distrib] at ht
  linarith

/-- Aggregate common-neighbor capacity, after the pair budget and row budget. -/
theorem srg_triangle_global_capacity
    (N k D B M H T F E : ℝ)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hslots : 0 ≤ N * k - B)
    (hbudget : 0 ≤ H + M * T + F)
    (hcap : H^2 ≤ (N * k - B) * (H + M * T + F))
    (hT : T ≤ (D - 1) * B) (hH : H ≤ k * B) (hF : F ≤ E) :
    H^2 ≤ N * k * ((k + M * (D - 1)) * B + E) := by
  have h₁ := mul_le_mul_of_nonneg_left hT hM
  have hr : H + M * T + F ≤ (k + M * (D - 1)) * B + E := by
    nlinarith
  have hl : N * k - B ≤ N * k := by linarith
  exact hcap.trans (mul_le_mul hl hr hbudget (le_trans hslots hl))

/-- Two complementary signed discrepancy estimates cancel the template slope. -/
theorem srg_triangle_low_density (beta rho delta a h E : ℝ)
    (hb : 0 ≤ beta) (hr : 2 * rho ≤ beta)
    (h₁ : delta - (beta - 2 * rho) * a - 2 * h ≤ E)
    (h₂ : -delta + beta * a ≤ E) :
    (beta - rho) * E ≥ rho * delta - beta * h := by
  have h₃ := mul_le_mul_of_nonneg_left h₁ hb
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hr)
  nlinarith

/-- In the high triangle-free-density regime the signed bound is already monotone. -/
theorem srg_triangle_high_density (beta rho delta a h E : ℝ)
    (ha : 0 ≤ a) (hr : beta ≤ 2 * rho)
    (h₁ : delta - (beta - 2 * rho) * a - 2 * h ≤ E) :
    delta - 2 * h ≤ E := by
  have h₂ := mul_nonneg (sub_nonneg.mpr hr) ha
  nlinarith

/-- The exact local codegree capacity for the order-4000 parameter profile. -/
theorem srg_triangle_order4000 (b : ℤ)
    (hodd : b % 2 = 1)
    (hcap : 64 * b ≤ (93 - b) * (b + 7)) :
    b ≤ 37 := by
  by_contra! h
  have h39 : 39 ≤ b := by omega
  have hp := mul_nonneg (show 0 ≤ b - 39 by omega)
    (show 0 ≤ b + 17 by omega)
  nlinarith

end Erdos552

#print axioms Erdos552.srg_triangle_signed_partition
#print axioms Erdos552.srg_triangle_global_capacity
#print axioms Erdos552.srg_triangle_low_density
#print axioms Erdos552.srg_triangle_high_density
#print axioms Erdos552.srg_triangle_order4000
