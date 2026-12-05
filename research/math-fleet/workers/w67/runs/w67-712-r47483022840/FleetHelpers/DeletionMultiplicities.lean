import FleetHelpers.RepeatedDeletion

namespace FleetHelpers.RepeatedDeletion

theorem sum_le_one (base : Nat) (xs : List Nat)
    (hcap : ∀ x ∈ xs, x ≤ base + 1) :
    xs.sum ≤ base * xs.length + occurrences (base + 1) xs := by
  induction xs with
  | nil => simp [occurrences]
  | cons x xs ih =>
    have hx := hcap x (by simp)
    have hxs : ∀ y ∈ xs, y ≤ base + 1 := fun y hy => hcap y (by simp [hy])
    have htail := ih hxs
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ, occurrences]
    split <;> omega

theorem three_405_at_order18_485 (xs : List Nat) (len : xs.length = 18)
    (total : xs.sum = 7275) (hcap : ∀ x ∈ xs, x ≤ 405) : 3 ≤ occurrences 405 xs := by
  have h := sum_le_one 404 xs hcap
  change xs.sum ≤ 404 * xs.length + occurrences 405 xs at h
  omega

theorem four_485_at_order19_575 (xs : List Nat) (len : xs.length = 19)
    (total : xs.sum = 9200) (hcap : ∀ x ∈ xs, x ≤ 485) : 4 ≤ occurrences 485 xs := by
  have h := sum_le_one 484 xs hcap
  change xs.sum ≤ 484 * xs.length + occurrences 485 xs at h
  omega

theorem seven_484_at_order19_574 (xs : List Nat) (len : xs.length = 19)
    (total : xs.sum = 9184) (hcap : ∀ x ∈ xs, x ≤ 484) : 7 ≤ occurrences 484 xs := by
  have h := sum_le_one 483 xs hcap
  change xs.sum ≤ 483 * xs.length + occurrences 484 xs at h
  omega

theorem six_404_at_order18_484 (xs : List Nat) (len : xs.length = 18)
    (total : xs.sum = 7260) (hcap : ∀ x ∈ xs, x ≤ 404) : 6 ≤ occurrences 404 xs := by
  have h := sum_le_one 403 xs hcap
  change xs.sum ≤ 403 * xs.length + occurrences 404 xs at h
  omega

end FleetHelpers.RepeatedDeletion

#print axioms FleetHelpers.RepeatedDeletion.three_405_at_order18_485
#print axioms FleetHelpers.RepeatedDeletion.four_485_at_order19_575
#print axioms FleetHelpers.RepeatedDeletion.seven_484_at_order19_574
#print axioms FleetHelpers.RepeatedDeletion.six_404_at_order18_484
