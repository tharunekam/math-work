import Std

namespace FleetHelpers.RepeatedDeletion

/-- Number of marked deletions that have a specified size. -/
def occurrences (a : Nat) : List Nat → Nat
  | [] => 0
  | x :: rest => (if x = a then 1 else 0) + occurrences a rest

theorem sum_le_three (base : Nat) (xs : List Nat)
    (hcap : ∀ x ∈ xs, x ≤ base + 3) :
    xs.sum ≤ base * xs.length + occurrences (base + 1) xs +
      2 * occurrences (base + 2) xs + 3 * occurrences (base + 3) xs := by
  induction xs with
  | nil => simp [occurrences]
  | cons x xs ih =>
    have hx := hcap x (by simp)
    have hxs : ∀ y ∈ xs, y ≤ base + 3 := fun y hy => hcap y (by simp [hy])
    have htail := ih hxs
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ, occurrences]
    split <;> split <;> split <;> omega

theorem sum_le_two (base : Nat) (xs : List Nat)
    (hcap : ∀ x ∈ xs, x ≤ base + 2) :
    xs.sum ≤ base * xs.length + occurrences (base + 1) xs +
      2 * occurrences (base + 2) xs := by
  induction xs with
  | nil => simp [occurrences]
  | cons x xs ih =>
    have hx := hcap x (by simp)
    have hxs : ∀ y ∈ xs, y ≤ base + 2 := fun y hy => hcap y (by simp [hy])
    have htail := ih hxs
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ, occurrences]
    split <;> split <;> omega

theorem order19_574 (xs : List Nat) (len : xs.length = 19) (total : xs.sum = 9184)
    (hcap : ∀ x ∈ xs, x ≤ 486) :
    2 ≤ occurrences 484 xs ∨ 2 ≤ occurrences 485 xs ∨ 2 ≤ occurrences 486 xs := by
  have h := sum_le_three 483 xs hcap
  change xs.sum ≤ 483 * xs.length + occurrences 484 xs +
    2 * occurrences 485 xs + 3 * occurrences 486 xs at h
  omega

theorem order18_484 (xs : List Nat) (len : xs.length = 18) (total : xs.sum = 7260)
    (hcap : ∀ x ∈ xs, x ≤ 405) :
    2 ≤ occurrences 404 xs ∨ 2 ≤ occurrences 405 xs := by
  have h := sum_le_two 403 xs hcap
  change xs.sum ≤ 403 * xs.length + occurrences 404 xs + 2 * occurrences 405 xs at h
  omega

theorem order17_404 (xs : List Nat) (len : xs.length = 17) (total : xs.sum = 5656)
    (hcap : ∀ x ∈ xs, x ≤ 335) :
    2 ≤ occurrences 333 xs ∨ 2 ≤ occurrences 334 xs ∨ 2 ≤ occurrences 335 xs := by
  have h := sum_le_three 332 xs hcap
  change xs.sum ≤ 332 * xs.length + occurrences 333 xs +
    2 * occurrences 334 xs + 3 * occurrences 335 xs at h
  omega

end FleetHelpers.RepeatedDeletion

#print axioms FleetHelpers.RepeatedDeletion.order19_574
#print axioms FleetHelpers.RepeatedDeletion.order18_484
#print axioms FleetHelpers.RepeatedDeletion.order17_404
