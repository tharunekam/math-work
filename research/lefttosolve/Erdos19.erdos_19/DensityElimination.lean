import Mathlib

namespace Erdos19Packing

/-- Eliminate the total incidence count u between a lower bound on u and
the second-moment bound for the sizes of disjoint-from-x lines. -/
theorem eliminate_incidence_mass {L T u s V : ℕ}
    (lower : L ≤ T * u) (second : u * u ≤ s * (V + u)) :
    L * L ≤ s * (T * T * V + T * L) := by
  by_cases zero : V + u = 0
  · have uz : u = 0 := by omega
    simp [uz] at lower
    simp [lower]
  have a := Nat.mul_le_mul_right V (Nat.mul_le_mul lower lower)
  have b := Nat.mul_le_mul_right (L * u) lower
  have c := Nat.mul_le_mul_right (T * T * V + T * L) second
  have scaled :
      (L * L) * (V + u) ≤ (s * (T * T * V + T * L)) * (V + u) := by
    calc
      _ ≤ (u * u) * (T * T * V + T * L) := by nlinarith only [a,b]
      _ ≤ _ := by nlinarith only [c]
  exact Nat.le_of_mul_le_mul_right scaled (Nat.pos_of_ne_zero zero)

end Erdos19Packing
