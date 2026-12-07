import Mathlib

namespace MathFleet.W28

/-- Polynomial lower bounds uniform on K imply uniform small-ball peaks. -/
theorem submask_uniform_small_balls
    (K : Set ℝ) (mass : ℝ → ℝ → ℝ) (k : ℕ)
    (blocks : ∀ b : ℕ, 0 < b → ∃ c : ℝ, 0 < c ∧
      ∀ T : ℝ, ∃ p : ℝ, T < p ∧ ∀ x ∈ K, c / p ^ k ≤ mass x (2 / p ^ b)) :
    ∀ m : ℕ, 0 < m → ∀ A ε : ℝ, 0 < A → 0 < ε →
      ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ x ∈ K, A * r < (mass x r) ^ m := by
  intro m _ A ε _ hε
  obtain ⟨c, hc, hblocks⟩ := blocks (k * m + 1) (Nat.succ_pos _)
  obtain ⟨p, hp, hx⟩ := hblocks (max (max 1 (2 / ε)) (2 * A / c ^ m))
  have hp₁ : 1 < p :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hp₀ : 0 < p := lt_trans zero_lt_one hp₁
  have hεp : 2 / ε < p :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hAp : 2 * A / c ^ m < p := lt_of_le_of_lt (le_max_right _ _) hp
  have hpow : 1 ≤ p ^ (k * m) := one_le_pow₀ hp₁.le
  have hlarge : p ≤ p ^ (k * m + 1) := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hp₀.le
  refine ⟨2 / p ^ (k * m + 1), by positivity, ?_, ?_⟩
  · apply (div_lt_iff₀ (pow_pos hp₀ _)).2
    have hh := (div_lt_iff₀ hε).1 hεp
    calc
      2 < ε * p := by simpa only [mul_comm] using hh
      _ ≤ ε * p ^ (k * m + 1) := mul_le_mul_of_nonneg_left hlarge hε.le
  · intro x hK
    have hbound := pow_le_pow_left₀ (show 0 ≤ c / p ^ k by positivity) (hx x hK) m
    rw [div_pow, ← pow_mul] at hbound
    refine lt_of_lt_of_le ?_ hbound
    rw [pow_succ]
    apply (lt_div_iff₀ (pow_pos hp₀ _)).2
    calc
      A * (2 / (p ^ (k * m) * p)) * p ^ (k * m) = 2 * A / p := by
        field_simp [ne_of_gt hp₀] <;> ring
      _ < c ^ m := by
        apply (div_lt_iff₀ hp₀).2
        simpa only [mul_comm] using (div_lt_iff₀ (pow_pos hc m)).1 hAp

end MathFleet.W28
