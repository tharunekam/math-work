import Mathlib

/-! Averaging a full box of previous shifts before taking another square root.
The normalization may exceed the box cardinality, as in shifts 1 ≤ h < H.
-/

namespace Fleet687.ClassicalPairs
open Finset

private theorem mean_square_step {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    {L A B : ℝ} (hL : 0 < L) (hc : (s.card : ℝ) ≤ L) (hA : 0 ≤ A)
    (hf : ∀ i ∈ s, f i ^ 2 ≤ A + B * g i) :
    ((∑ i ∈ s, f i) / L) ^ 2 ≤ A + B * ((∑ i ∈ s, g i) / L) := by
  have cs : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  have hs := sum_le_sum hf
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hs
  have bound : (∑ i ∈ s, f i) ^ 2 ≤ L * (L * A + B * ∑ i ∈ s, g i) :=
    (cs.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ ↦ sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hs.trans
        (add_le_add_right (mul_le_mul_of_nonneg_right hc hA) _)) hL.le)
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hL)).2
  calc
    _ ≤ _ := bound
    _ = _ := by field_simp [hL.ne'] <;> ring

theorem average_correlation_step {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (g : ι → ℕ → ℝ) {L : ℝ} {H : ℕ} (hL : 0 < L)
    (hc : (s.card : ℝ) ≤ L) (hH : 0 < H)
    (hf : ∀ i ∈ s, f i ^ 2 ≤ 4 / (H : ℝ) + 4 * ((∑ h ∈ Ico 1 H, g i h) / H)) :
    ((∑ i ∈ s, f i) / L) ^ 2 ≤
      4 / (H : ℝ) + 4 * ((∑ z ∈ s ×ˢ Ico 1 H, g z.1 z.2) / (L * H)) := by
  have Hpos : 0 < (H : ℝ) := by exact_mod_cast hH
  have main := mean_square_step s f (fun i ↦ (∑ h ∈ Ico 1 H, g i h) / H)
    hL hc (by positivity : 0 ≤ 4 / (H : ℝ)) hf
  rw [sum_product']
  simpa only [sum_div, div_div, mul_comm (H : ℝ) L] using main

theorem product_box_mean {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) (L H : ℝ) :
    (∑ z ∈ s ×ˢ t, f z.1 * g z.2) / (L * H) =
      ((∑ i ∈ s, f i) / L) * ((∑ h ∈ t, g h) / H) := by
  rw [sum_product]
  simp only [← mul_sum, ← sum_mul, div_mul_div_comm]

#print axioms average_correlation_step
#print axioms product_box_mean
end Fleet687.ClassicalPairs
