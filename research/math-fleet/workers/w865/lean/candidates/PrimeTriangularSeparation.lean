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

/-- For a prime q, the triangular exponents in the first (q+1)/2 positions
of the registered sequence have pairwise differences prime to q. -/
theorem prime_avoids_triangle_difference (q n j k : ℕ) (hq : q.Prime)
    (hn : 2 * n ≤ q + 1) (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ n) :
    ¬ q ∣ (k * (k - 1) / 2 - j * (j - 1) / 2) := by
  have hjd : j * (j - 1) ≤ k * (k - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hle : j * (j - 1) / 2 ≤ k * (k - 1) / 2 := by omega
  have hprod : (k - j) * (j + k - 1) + j * (j - 1) = k * (k - 1) := by
    obtain ⟨a, ha⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, k = (a + 1) + (b + 1) := ⟨k - j - 1, by omega⟩
    subst j
    subst k
    have h₁ : a + 1 + (b + 1) - (a + 1) = b + 1 := by omega
    have h₂ : a + 1 + (a + 1 + (b + 1)) - 1 = a + (a + 1 + (b + 1)) := by omega
    have h₃ : a + 1 + (b + 1) - 1 = a + (b + 1) := by omega
    have h₄ : a + 1 - 1 = a := by omega
    rw [h₁, h₂, h₃, h₄]
    ring
  intro h
  obtain ⟨u, hu⟩ := h
  have htwok := twice_triangle k
  have htwoj := twice_triangle j
  have he : (k - j) * (j + k - 1) = 2 * (q * u) := by omega
  have hdiv : q ∣ (k - j) * (j + k - 1) :=
    ⟨2 * u, by rw [he]; ring⟩
  rcases hq.dvd_mul.mp hdiv with hsmall | hsum
  · have := Nat.le_of_dvd (show 0 < k - j by omega) hsmall
    omega
  · have := Nat.le_of_dvd (show 0 < j + k - 1 by omega) hsum
    omega

end MathFleet.W865
