import Mathlib

namespace Erdos552

/-- Transport a deviation through a symmetric square root; this is the
matrix identity underlying all endpoint moment tests. -/
theorem endpoint_moment_transport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hA : A.transpose = A)
    (Z : Matrix ι Unit ℤ) (m : ℕ) :
    (A * Z).transpose * (A ^ 2) ^ m * (A * Z) =
      Z.transpose * (A ^ 2) ^ (m + 1) * Z := by
  rw [Matrix.transpose_mul, hA]
  have hm : A * (A ^ 2) ^ m * A = (A ^ 2) ^ (m + 1) := by
    simp only [← pow_mul]
    calc
      A * A ^ (2 * m) * A = A ^ (1 + 2 * m + 1) := by
        rw [pow_add, pow_add, pow_one]
      _ = A ^ (2 * (m + 1)) := by
        congr 1
        omega
  calc
    _ = Z.transpose * (A * (A ^ 2) ^ m * A) * Z := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hm]

/-- The sign test at the two endpoints follows from symmetry and the zero diagonal. -/
theorem endpoint_diagonal_sign (a b c u v : ℤ)
    (ha : a = 0) (hc : c = 0) (hb : b = 0 ∨ b = 1)
    (hu : u = a - b) (hv : v = b - c) :
    (u = 0 ∧ v = 0) ∨ (u = -1 ∧ v = 1) := by
  rcases hb with hb | hb <;> omega

/-- If two binary columns are disjoint their difference recovers both entries. -/
theorem endpoint_disjoint_binary (a b w : ℤ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hd : a * b = 0) (hw : w = a - b) :
    (a = 1 ↔ w = 1) ∧ (b = 1 ↔ w = -1) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp_all <;> omega

end Erdos552

#print axioms Erdos552.endpoint_moment_transport
#print axioms Erdos552.endpoint_diagonal_sign
#print axioms Erdos552.endpoint_disjoint_binary
