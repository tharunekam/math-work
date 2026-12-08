import Mathlib

private def refVolume (x y z : Fin 4 → ℤ) : ℤ :=
  (x 1 - x 0) * ((y 2 - y 0) * (z 3 - z 0) - (y 3 - y 0) * (z 2 - z 0)) -
  (y 1 - y 0) * ((x 2 - x 0) * (z 3 - z 0) - (x 3 - x 0) * (z 2 - z 0)) +
  (z 1 - z 0) * ((x 2 - x 0) * (y 3 - y 0) - (x 3 - x 0) * (y 2 - y 0))

def W28Expected : Prop :=
  (∀ (x y : Fin 4 → ℤ) (a b c d : ℤ), 0 < a →
      |refVolume x y (fun i => a * (x i * y i) + b * x i + c * y i + d)| < a →
      refVolume x y (fun i => x i * y i) = 0) ∧
    (∀ (p q A B C D : ℤ), A * p * q + B * p + C * q + D = 0 →
      (A * p + C) * (A * q + B) = B * C - A * D)
