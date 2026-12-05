import FleetHelpers.DeletionMultiplicities

namespace FleetHelpers.RepeatedDeletion

/-- Marked vertex deletions of a given cardinality with a specified saturation status. -/
def bySaturation (size : Nat) (saturated : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (n, s) :: rest =>
      (if n = size ∧ s = saturated then 1 else 0) + bySaturation size saturated rest

theorem count_saturation_partition (size : Nat) (xs : List (Nat × Bool)) :
    occurrences size (xs.map Prod.fst) =
      bySaturation size true xs + bySaturation size false xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n,s⟩ := x
    by_cases hn : n = size
    · subst n
      cases s <;> simp [occurrences, bySaturation, ih] <;> omega
    · cases s <;> simp [occurrences, bySaturation, hn, ih]

theorem three_220_at_order15_274 (xs : List Nat) (len : xs.length = 15)
    (total : xs.sum = 3288) (hcap : ∀ x ∈ xs, x ≤ 220) :
    3 ≤ occurrences 220 xs := by
  have h := sum_le_one 219 xs hcap
  change xs.sum ≤ 219 * xs.length + occurrences 220 xs at h
  omega

theorem six_saturated_484_when_max_484 (xs : List (Nat × Bool))
    (len : xs.length = 19) (total : (xs.map Prod.fst).sum = 9184)
    (hcap : ∀ x ∈ xs.map Prod.fst, x ≤ 484) (single : bySaturation 484 false xs ≤ 1) :
    6 ≤ bySaturation 484 true xs := by
  have h := seven_484_at_order19_574 (xs.map Prod.fst) (by simpa using len) total hcap
  have hs := count_saturation_partition 484 xs
  omega

theorem five_saturated_484_when_one_485 (xs : List (Nat × Bool))
    (len : xs.length = 19) (total : (xs.map Prod.fst).sum = 9184)
    (hcap : ∀ x ∈ xs.map Prod.fst, x ≤ 485)
    (one : occurrences 485 (xs.map Prod.fst) = 1) (all_sat : bySaturation 484 false xs = 0) :
    5 ≤ bySaturation 484 true xs := by
  have h := sum_le_two 483 (xs.map Prod.fst) hcap
  change (xs.map Prod.fst).sum ≤ 483 * (xs.map Prod.fst).length +
    occurrences 484 (xs.map Prod.fst) + 2 * occurrences 485 (xs.map Prod.fst) at h
  rw [List.length_map, len, total, one] at h
  have hs := count_saturation_partition 484 xs
  omega

end FleetHelpers.RepeatedDeletion
