module

public import Init

@[expose] public section

namespace Erdos41.FiniteGapDegree

private theorem rectangle (a x y : Nat) :
    a * (a + x + y) ≤ (a + x) * (a + y) := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_comm x a]
  omega

/-- If both sides of a rectangle are at least a, its area is at least
a times their sum minus a squared. -/
theorem large_piece (a k d b : Nat) (lower : a ≤ k)
    (budget : k * (d + 3 - k) ≤ b)
    (expense : b < a * (d + 3 - a)) : d + 3 < k + a := by
  by_cases doneCase : d + 3 < k + a
  · exact doneCase
  · have h := rectangle a (k - a) (d + 3 - k - a)
    have sumEq : a + (k - a) + (d + 3 - k - a) = d + 3 - a := by omega
    have leftEq : a + (k - a) = k := by omega
    have rightEq : a + (d + 3 - k - a) = d + 3 - k := by omega
    rw [sumEq, leftEq, rightEq] at h
    omega

/-- The incidence budget for a largest integer-gap template forces
all but at most one unit of the minimum degree into its size. -/
theorem half_piece {n d k : Nat} (size : 20 ≤ n) (degree : n + 2 ≤ 2 * d)
    (piece : 5 ≤ k) (budget : k * (d + 3 - k) ≤ 2 * n) : d ≤ k + 1 := by
  have h := large_piece 5 k d (2*n) piece budget (by omega)
  omega

/-- Whenever an outsider exists, the graph cannot exceed the finite
majority threshold. Equality fixes the exact template size. -/
theorem half_boundary {n d k : Nat} (size : 20 ≤ n) (degree : n + 2 ≤ 2 * d)
    (piece : 5 ≤ k) (inside : k ≤ n) (outside : d ≤ n - k + 1)
    (budget : k * (d + 3 - k) ≤ 2 * n) :
    2 * d = n + 2 ∧ 2 * k = n := by
  have h := half_piece size degree piece budget
  omega

/-- Removing the first template passes the (possibly equal) majority
threshold to the induced remainder. Equality fixes all three sizes. -/
theorem thirds_remainder {n d k : Nat} (size : 300 ≤ n) (degree : n + 9 ≤ 3 * d)
    (piece : 7 ≤ k) (inside : k ≤ n) (budget : k * (d + 3 - k) ≤ 2 * n) :
    n - k + 2 ≤ 2 * (d - 2) ∧
      (2 * (d - 2) = n - k + 2 → 3 * k = n ∧ 3 * d = n + 9) := by
  have h := large_piece 7 k d (2*n) piece budget (by omega)
  omega

end Erdos41.FiniteGapDegree

#print axioms Erdos41.FiniteGapDegree.large_piece
#print axioms Erdos41.FiniteGapDegree.half_boundary
#print axioms Erdos41.FiniteGapDegree.thirds_remainder
