import CubicInverseCore

namespace E138Regularity.Higher

/-- The one-third interval meets the strict and weak prime-size bounds
in the canonical local regularity statement. -/
theorem third_interval_has_registered_size (p : ℕ) (big : 12 ≤ p) :
    2 * (p / 3) < p ∧ p ≤ 4 * (p / 3) := by omega

/-- All vertices of a one-sided cube are in the supported host interval
exactly when the physical start lies in the shortened window. -/
theorem interval_cube_support_window (p M n H : ℕ) (S : Finset ℕ)
    (start : n < p) (nowrap : M + H < p) (zero : 0 ∈ S) (last : H ∈ S)
    (range : ∀ i ∈ S, i ≤ H) :
    (∀ i ∈ S, 1 ≤ (n + i) % p ∧ (n + i) % p ≤ M) ↔ 1 ≤ n ∧ n + H ≤ M := by
  constructor
  · intro inside
    obtain ⟨lower, upper⟩ := inside 0 zero
    simp only [Nat.add_zero, Nat.mod_eq_of_lt start] at lower upper
    have final := (inside H last).2
    rw [Nat.mod_eq_of_lt (by omega : n + H < p)] at final
    exact ⟨lower, final⟩
  · rintro ⟨lower, upper⟩ i hi
    have bound := range i hi
    rw [Nat.mod_eq_of_lt (by omega : n + i < p)]
    omega

/-- The two opposite physical parity contributions stay quantitatively
separated even after the interval cutoff and the digit-carry error. -/
theorem interval_parity_gap (main opposite width err : ℝ)
    (size : 3 / 10 ≤ width) (small_error : err ≤ 1 / 25)
    (main_bound : 5 / 6 * width - err ≤ main)
    (opposite_bound : opposite ≤ 1 / 32 + err) : 1 / 8 < main - opposite := by
  linarith

end E138Regularity.Higher
