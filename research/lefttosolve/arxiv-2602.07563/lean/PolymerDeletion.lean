import Mathlib

open scoped BigOperators

namespace WastlundPolymers

theorem prefixControl (K : ℕ) (Z : ℕ → ℂ) (a : ℕ → ℕ → ℂ)
    (base : Z 0 = 1)
    (row : ∀ j < K, Z (j + 1) = Z j + ∑ s ∈ Finset.range (j + 1), a j s * Z (j - s))
    (small : ∀ j < K, (∑ s ∈ Finset.range (j + 1), ‖a j s‖ * (2 : ℝ) ^ s) < 1 / 2) :
    ∀ j ≤ K, 0 < ‖Z j‖ ∧ ∀ s ≤ j, ‖Z (j - s)‖ ≤ (2 : ℝ) ^ s * ‖Z j‖ := by
  intro j
  induction j with
  | zero =>
    intro hj
    constructor
    · simp [base]
    · intro s hs
      have he : s = 0 := by omega
      simp [he]
  | succ j ih =>
    intro hj
    have hjK : j < K := by omega
    obtain ⟨hpos, hback⟩ := ih (by omega)
    let A := ∑ s ∈ Finset.range (j + 1), a j s * Z (j - s)
    have ha : ‖A‖ ≤ (∑ s ∈ Finset.range (j + 1), ‖a j s‖ * (2 : ℝ) ^ s) * ‖Z j‖ := by
      calc
        ‖A‖ ≤ ∑ s ∈ Finset.range (j + 1), ‖a j s * Z (j - s)‖ := norm_sum_le _ _
        _ ≤ ∑ s ∈ Finset.range (j + 1), ‖a j s‖ * ((2 : ℝ) ^ s * ‖Z j‖) := by
          apply Finset.sum_le_sum
          intro s hs
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact hback s (by have := Finset.mem_range.mp hs; omega)
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s hs
          ring
    have hlt : ‖A‖ < (1 / 2 : ℝ) * ‖Z j‖ :=
      lt_of_le_of_lt ha (mul_lt_mul_of_pos_right (small j hjK) hpos)
    have he : Z (j + 1) = Z j + A := row j hjK
    have htri : ‖Z j‖ ≤ ‖Z (j + 1)‖ + ‖A‖ := by
      calc
        ‖Z j‖ = ‖Z (j + 1) - A‖ := by rw [he]; simp
        _ ≤ _ := norm_sub_le _ _
    have hadj : ‖Z j‖ ≤ 2 * ‖Z (j + 1)‖ := by linarith
    constructor
    · linarith
    · intro s hs
      cases s with
      | zero => simp
      | succ s =>
        have hp : 0 ≤ (2 : ℝ) ^ s := by positivity
        calc
          ‖Z (j + 1 - (s + 1))‖ = ‖Z (j - s)‖ := by rw [Nat.succ_sub_succ_eq_sub]
          _ ≤ (2 : ℝ) ^ s * ‖Z j‖ := hback s (by omega)
          _ ≤ (2 : ℝ) ^ s * (2 * ‖Z (j + 1)‖) := mul_le_mul_of_nonneg_left hadj hp
          _ = (2 : ℝ) ^ (s + 1) * ‖Z (j + 1)‖ := by rw [pow_succ]; ring

theorem partitionNonzero (K : ℕ) (Z : ℕ → ℂ) (a : ℕ → ℕ → ℂ)
    (base : Z 0 = 1)
    (row : ∀ j < K, Z (j + 1) = Z j + ∑ s ∈ Finset.range (j + 1), a j s * Z (j - s))
    (small : ∀ j < K, (∑ s ∈ Finset.range (j + 1), ‖a j s‖ * (2 : ℝ) ^ s) < 1 / 2) :
    Z K ≠ 0 :=
  norm_pos_iff.mp (prefixControl K Z a base row small K (le_refl K)).1

end WastlundPolymers
