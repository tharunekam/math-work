prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace Erdos101.FieldObstruction

/-- The point and line counts from two parallel finite-field slices meet the global
spectrum and Melchior inequalities while attaining density at least 1/32. -/
theorem two_slice_arithmetic (m t : Nat) (hm : 4 ≤ m)
    (ht : 6 * t = m * (m - 1)) :
    2 * (m * m) + 12 * t = (2 * m) * (2 * m - 1) ∧
    3 + t ≤ m * m ∧
    (2 * m) * (2 * m) ≤ 32 * t := by
  have hprev : m - 1 + 1 = m := by omega
  have hsq : m * (m - 1) + m = m * m := by
    calc m * (m - 1) + m = m * (m - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
         _ = m * m := by rw [hprev]
  have htriple : m * 3 ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
  have hdouble : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  have hexpand : (2 * m) * (2 * m - 1) = 4 * (m * (m - 1)) + 2 * m := by
    rw [← hdouble, Nat.mul_add, Nat.mul_one]
    have hh : (2 * m) * (2 * (m - 1)) = 4 * (m * (m - 1)) := by
      rw [Nat.mul_left_comm (2 * m) 2, Nat.mul_assoc]
      omega
    rw [hh]
  have hdoubleSq : (2 * m) * (2 * m) = 4 * (m * m) := by
    rw [Nat.mul_left_comm (2 * m) 2, Nat.mul_assoc]
    omega
  exact ⟨by omega, by omega, by omega⟩

#print axioms two_slice_arithmetic
end Erdos101.FieldObstruction
