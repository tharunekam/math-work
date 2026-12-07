import Init

namespace E138Regularity.Higher

/-- Number of rows containing at least a 1 / (2D) fraction of p shifts. -/
def richFiberCount (p D : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    if p ≤ (2 * D) * x then richFiberCount p D xs + 1 else richFiberCount p D xs

private theorem fiber_mass_upper (p D : Nat) (rows : List Nat)
    (cap : ∀ x ∈ rows, x ≤ p) :
    (2 * D) * rows.sum ≤ rows.length * p + ((2 * D) * richFiberCount p D rows) * p := by
  induction rows with
  | nil => simp [richFiberCount]
  | cons x xs ih =>
    have hx := cap x (by simp)
    have tail := ih (fun y hy => cap y (by simp [hy]))
    have major := Nat.mul_le_mul_left (2 * D) hx
    by_cases h : p ≤ (2 * D) * x
    · rw [richFiberCount, if_pos h]
      change (2 * D) * (x + xs.sum) ≤ (xs.length + 1) * p +
        ((2 * D) * (richFiberCount p D xs + 1)) * p
      rw [Nat.mul_add (2 * D) x xs.sum, Nat.add_mul xs.length 1 p, Nat.one_mul,
        Nat.mul_add (2 * D) (richFiberCount p D xs) 1, Nat.mul_one,
        Nat.add_mul ((2 * D) * richFiberCount p D xs) (2 * D) p]
      omega
    · have minor : (2 * D) * x ≤ p := by omega
      rw [richFiberCount, if_neg h]
      change (2 * D) * (x + xs.sum) ≤ (xs.length + 1) * p +
        ((2 * D) * richFiberCount p D xs) * p
      rw [Nat.mul_add (2 * D) x xs.sum, Nat.add_mul xs.length 1 p, Nat.one_mul]
      omega

/-- When the full tuple set has density at least 1/D, at least a 1/(2D)
fraction of the fixed tails retain a 1/(2D) fraction of good last shifts.
Each row is the cardinality of the good shifts at one fixed tail. -/
theorem derivative_dense_fiber_count {p D : Nat} (hp : 0 < p) (rows : List Nat)
    (cap : ∀ x ∈ rows, x ≤ p) (total : rows.length * p ≤ D * rows.sum) :
    rows.length ≤ (2 * D) * richFiberCount p D rows := by
  have upper := fiber_mass_upper p D rows cap
  have twice := Nat.mul_le_mul_left 2 total
  rw [← Nat.mul_assoc 2 D rows.sum] at twice
  apply Nat.le_of_mul_le_mul_right _ hp
  omega

/-- Deleting the zero shift from one rich row costs at most one point.
When p ≥ 4D, the remaining nonzero shifts still have density at least
1/(4D) in the entire cyclic group. -/
theorem derivative_nonzero_fiber_count {p D good nonzero : Nat}
    (enough : 4 * D ≤ p) (rich : p ≤ (2 * D) * good)
    (drop : good ≤ nonzero + 1) :
    p ≤ (4 * D) * nonzero := by
  have cut := Nat.mul_le_mul_left (2 * D) drop
  rw [Nat.mul_add, Nat.mul_one] at cut
  have scale : (4 * D) * nonzero = 2 * ((2 * D) * nonzero) := by
    simp only [← Nat.mul_assoc]
  omega

end E138Regularity.Higher
