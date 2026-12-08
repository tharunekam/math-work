import Mathlib

/-! Averaging a full box of previous shifts before taking another square root.
The normalization may exceed the box cardinality, as in shifts 1 ≤ h < H.
-/

namespace Fleet687.ClassicalPairs
open Finset

theorem mean_square_step {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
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

/-- A uniform constant survives every square root in the iterated A-process.
The bound at level j is proportional to W^(2^j). -/
theorem iterate_correlation_means (r : ℕ) (t : ℕ → ℝ) {A B W : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (step : ∀ j, j < r → t j ^ 2 ≤ A * (W ^ (2^(j+1)) + t (j+1)))
    (terminal : t r ≤ B * W^(2^r)) :
    t 0 ≤ max 1 (max (2*A) B) * W := by
  let K := max 1 (max (2*A) B)
  have k1 : 1 ≤ K := le_max_left _ _
  have kb : B ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have ka : 2*A ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have kn : 0 ≤ K := by linarith
  have budget : A * (1+K) ≤ K^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ka) kn, mul_nonneg hA (sub_nonneg.mpr k1)]
  have backward (d : ℕ) (hd : d ≤ r) : t (r-d) ≤ K * W^(2^(r-d)) := by
    induction d with
    | zero =>
      simpa using terminal.trans (mul_le_mul_of_nonneg_right kb (pow_nonneg hW _))
    | succ d ih =>
      let j := r-(d+1)
      have idx : j+1 = r-d := by dsimp [j]; omega
      have nextBound : t (j+1) ≤ K * W^(2^(j+1)) := by
        rw [idx]
        exact ih (by omega)
      have bound : t j ^ 2 ≤ (K * W^(2^j))^2 := by
        calc
          t j ^ 2 ≤ A * (W^(2^(j+1)) + t (j+1)) := step j (by dsimp [j]; omega)
          _ ≤ A * (W^(2^(j+1)) + K * W^(2^(j+1))) :=
            mul_le_mul_of_nonneg_left (add_le_add_left nextBound _) hA
          _ = (A*(1+K))*W^(2^(j+1)) := by ring
          _ ≤ K^2*W^(2^(j+1)) := mul_le_mul_of_nonneg_right budget (pow_nonneg hW _)
          _ = (K * W^(2^j))^2 := by rw [mul_pow, ← pow_mul, pow_succ (2:ℕ) j]
      simpa only [Real.sqrt_sq (mul_nonneg kn (pow_nonneg hW _))] using Real.le_sqrt_of_sq_le bound
  simpa [K] using backward r le_rfl

#print axioms iterate_correlation_means

#print axioms average_correlation_step
#print axioms product_box_mean
end Fleet687.ClassicalPairs
