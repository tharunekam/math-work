import Mathlib

namespace MathFleet.W28.Bilinear

/-- Signed determinant of the three differences from the first lattice point. -/
def volume (x y z : Fin 4 → ℤ) : ℤ :=
  (x 1 - x 0) * ((y 2 - y 0) * (z 3 - z 0) - (y 3 - y 0) * (z 2 - z 0)) -
  (y 1 - y 0) * ((x 2 - x 0) * (z 3 - z 0) - (x 3 - x 0) * (z 2 - z 0)) +
  (z 1 - z 0) * ((x 2 - x 0) * (y 3 - y 0) - (x 3 - x 0) * (y 2 - y 0))

/-- Determinant vanishing in a thin integer strip and the divisor equation on a bilinear curve. -/
theorem thin_graph_constraints :
    (∀ (x y : Fin 4 → ℤ) (a b c d : ℤ), 0 < a →
      |volume x y (fun i => a * (x i * y i) + b * x i + c * y i + d)| < a →
      volume x y (fun i => x i * y i) = 0) ∧
    (∀ (p q A B C D : ℤ), A * p * q + B * p + C * q + D = 0 →
      (A * p + C) * (A * q + B) = B * C - A * D) := by
  constructor
  · intro x y a b c d ha hsmall
    have hvol : volume x y (fun i => a * (x i * y i) + b * x i + c * y i + d) =
        a * volume x y (fun i => x i * y i) := by
      unfold volume
      ring
    rw [hvol, abs_mul, abs_of_pos ha] at hsmall
    by_contra hn
    have hpos : 0 < |volume x y (fun i => x i * y i)| := abs_pos.mpr hn
    have hone : (1 : ℤ) ≤ |volume x y (fun i => x i * y i)| := by omega
    have hge := mul_le_mul_of_nonneg_left hone ha.le
    rw [mul_one] at hge
    exact (not_lt_of_ge hge) hsmall
  · intro p q A B C D heq
    linear_combination A * heq

end MathFleet.W28.Bilinear
