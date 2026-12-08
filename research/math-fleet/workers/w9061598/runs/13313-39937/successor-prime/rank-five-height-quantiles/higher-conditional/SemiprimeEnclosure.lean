import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace E1052.Semiprime

/-- Two primary factors at least L give the exact integer envelope used for root isolation. -/
theorem shifted_product_upper (p q L : ℕ) (hp : L ≤ p) (hq : L ≤ q) :
    (p + 1) * (q + 1) * L ^ 2 ≤ p * q * (L + 1) ^ 2 := by
  have ap : (p + 1) * L ≤ p * (L + 1) := by nlinarith only [hp]
  have aq : (q + 1) * L ≤ q * (L + 1) := by nlinarith only [hq]
  calc
    (p + 1) * (q + 1) * L ^ 2 = ((p + 1) * L) * ((q + 1) * L) := by ring
    _ ≤ (p * (L + 1)) * (q * (L + 1)) := Nat.mul_le_mul ap aq
    _ = p * q * (L + 1) ^ 2 := by ring

/-- The lower endpoint is strict, including when a primary is one. -/
theorem shifted_product_lower (p q : ℕ) :
    p * q < (p + 1) * (q + 1) := by
  nlinarith only [Nat.zero_le p, Nat.zero_le q]

/-- Substitute the affine terminal and its two successor cofactors on both sides. -/
theorem terminal_enclosure (p q L t d f : ℕ)
    (hp : L ≤ p) (hq : L ≤ q)
    (hpt : p + 1 = 2 * t * d) (hqf : q + 1 = 2 * f) :
    p * q < 4 * t * d * f ∧
    (4 * t * d * f) * L ^ 2 ≤ (p * q) * (L + 1) ^ 2 := by
  have hprod : (p + 1) * (q + 1) = 4 * t * d * f := by
    rw [hpt, hqf]
    ring
  constructor
  · rw [← hprod]
    exact shifted_product_lower p q
  · rw [← hprod]
    exact shifted_product_upper p q L hp hq

end E1052.Semiprime
