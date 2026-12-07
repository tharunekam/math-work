import OMAStatements.S_oeis_a392775
import Mathlib.Tactic

namespace MathFleet.W865

private theorem twice_triangle (k : ℕ) :
    2 * (k * (k - 1) / 2) = k * (k - 1) := by
  cases k with
  | zero => decide
  | succ t =>
    rw [Nat.succ_sub_one]
    by_cases ht : t % 2 = 0
    · obtain ⟨s, hs⟩ : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
      subst t
      change 2 * (((2 * s + 1) * (2 * s)) / 2) = (2 * s + 1) * (2 * s)
      have h : (2 * s + 1) * (2 * s) = 2 * ((2 * s + 1) * s) := by ring
      rw [h]
      omega
    · obtain ⟨s, hs⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
      subst t
      change 2 * (((2 * s + 1 + 1) * (2 * s + 1)) / 2) =
        (2 * s + 1 + 1) * (2 * s + 1)
      have h : (2 * s + 1 + 1) * (2 * s + 1) = 2 * ((s + 1) * (2 * s + 1)) := by ring
      rw [h]
      omega

theorem triangular_collision_witness :
    ∀ (x r : ℕ), 0 < x → ∃ j : ℕ, 1 ≤ j ∧ j < x + r + 1 ∧
    (x + r + 1) * (x + r + 1 - 1) / 2 = j * (j - 1) / 2 + x * (2 * r + 1) := by
  intro x r hx
  by_cases h : r < x
  · obtain ⟨s, hs⟩ : ∃ s, x = r + s + 1 := ⟨x - r - 1, by omega⟩
    subst x
    refine ⟨s + 1, by omega, by omega, ?_⟩
    have hk := twice_triangle (r + s + 1 + r + 1)
    have hj := twice_triangle (s + 1)
    have hprod :
        (r + s + 1 + r + 1) * (r + s + 1 + r + 1 - 1) =
        (s + 1) * (s + 1 - 1) + 2 * ((r + s + 1) * (2 * r + 1)) := by
      simp only [Nat.add_sub_cancel]
      ring
    omega
  · obtain ⟨s, hs⟩ : ∃ s, r = x + s := ⟨r - x, by omega⟩
    subst r
    refine ⟨s + 1, by omega, by omega, ?_⟩
    have hk := twice_triangle (x + (x + s) + 1)
    have hj := twice_triangle (s + 1)
    have hprod :
        (x + (x + s) + 1) * (x + (x + s) + 1 - 1) =
        (s + 1) * (s + 1 - 1) + 2 * (x * (2 * (x + s) + 1)) := by
      simp only [Nat.add_sub_cancel]
      ring
    omega

end MathFleet.W865
