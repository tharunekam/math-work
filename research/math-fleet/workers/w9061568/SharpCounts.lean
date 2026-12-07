prelude
import Init.Omega

namespace FourPointLines

/-- Pair counting and Melchior can simultaneously attain equality numerically
at arbitrarily large sizes. No geometric realization is asserted. -/
theorem sharp_numerical_counts (k : Nat) :
    let n := 14 * k + 3
    let four := k * (14 * k + 5)
    let two := four + 3
    2 * two + 12 * four = n * (n - 1) ∧
      two = four + 3 ∧ n * (n - 1) = 14 * four + 6 := by
  have h : (14 * k + 3) * (14 * k + 2) = 14 * (k * (14 * k + 5)) + 6 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega
  have pred : 14 * k + 3 - 1 = 14 * k + 2 := by omega
  dsimp only
  rw [pred, h]
  omega

#print axioms sharp_numerical_counts
end FourPointLines
