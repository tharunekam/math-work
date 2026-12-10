import Mathlib

namespace FleetHelpers.OccupancyReducedRecurrence

open Polynomial

/-- A common nonzero polynomial factor can be cancelled from the derivative identity. -/
theorem cancel_common (G d n C : Polynomial ℚ) (hg : G ≠ 0)
    (h : (G * d) * C.derivative = (G * n) * C) :
    d * C.derivative = n * C := by
  have hz : G * (d * C.derivative - n * C) = 0 := by
    calc
      _ = (G * d) * C.derivative - (G * n) * C := by ring
      _ = 0 := sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hg)

/-- Multiplying by one more polynomial updates the logarithmic derivative. -/
theorem append_factor (C D N A : Polynomial ℚ)
    (h : D * C.derivative = N * C) :
    (D * A) * (C * A).derivative =
      (N * A + D * A.derivative) * (C * A) := by
  rw [Polynomial.derivative_mul]
  calc
    _ = (D * C.derivative) * A ^ 2 + D * C * A * A.derivative := by ring
    _ = _ := by rw [h]; ring

/-- The same update for a repeated block with its own logarithmic derivative identity. -/
theorem append_block (C D N A B : Polynomial ℚ) (m : ℕ)
    (h : D * C.derivative = N * C)
    (hb : A * B.derivative = (m : Polynomial ℚ) * A.derivative * B) :
    (D * A) * (C * B).derivative =
      (N * A + (m : Polynomial ℚ) * D * A.derivative) * (C * B) := by
  rw [Polynomial.derivative_mul]
  calc
    _ = A * B * (D * C.derivative) + D * C * (A * B.derivative) := by ring
    _ = _ := by rw [h, hb]; ring

/-- Two derivative identities for the same nonzero polynomial determine the same ratio. -/
theorem cross_identity (C d n E F : Polynomial ℚ) (hc : C ≠ 0)
    (h : d * C.derivative = n * C)
    (h' : E * C.derivative = F * C) :
    E * n = F * d := by
  have hz : (E * n - F * d) * C = 0 := by
    calc
      _ = E * (n * C) - d * (F * C) := by ring
      _ = 0 := by rw [← h, ← h']; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hc)

/-- A coprime denominator divides every alternative denominator. -/
theorem denominator_dvd (d n E F : Polynomial ℚ)
    (hcop : IsCoprime d n) (h : E * n = F * d) : d ∣ E := by
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨a * E + b * F, ?_⟩
  calc
    E = E * (a * d + b * n) := by rw [hab, mul_one]
    _ = a * E * d + b * (E * n) := by ring
    _ = d * (a * E + b * F) := by rw [h]; ring

end FleetHelpers.OccupancyReducedRecurrence
