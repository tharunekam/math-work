import FleetHelpers.RepeatedDeletion

namespace FleetHelpers.RepeatedDeletion

theorem order18_weighted_exact_404 (xs : List Nat) (len : xs.length = 18)
    (total : xs.sum = 7260) (cap : ∀ x ∈ xs, x ≤ 405) :
    6 ≤ occurrences 404 xs + 2 * occurrences 405 xs := by
  have h := sum_le_two 403 xs cap
  change xs.sum ≤ 403 * xs.length + occurrences 404 xs + 2 * occurrences 405 xs at h
  omega

theorem order17_weighted_exact_333 (xs : List Nat) (len : xs.length = 17)
    (total : xs.sum = 5656) (cap : ∀ x ∈ xs, x ≤ 335) :
    12 ≤ occurrences 333 xs + 2 * occurrences 334 xs + 3 * occurrences 335 xs := by
  have h := sum_le_three 332 xs cap
  change xs.sum ≤ 332 * xs.length + occurrences 333 xs + 2 * occurrences 334 xs +
    3 * occurrences 335 xs at h
  omega

/-- Contribution of each unordered exact-404 pair to incidence at marked
    vertices. Its two flags record whether the respective endpoint is marked. -/
def markedPairIncidences : List (Bool × Bool) → Nat
  | [] => 0
  | (a, b) :: tail => (if a then 1 else 0) + (if b then 1 else 0) +
      markedPairIncidences tail

theorem markedPairIncidences_le (pairs : List (Bool × Bool)) :
    markedPairIncidences pairs ≤ 2 * pairs.length := by
  induction pairs with
  | nil => simp [markedPairIncidences]
  | cons p tail ih =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [markedPairIncidences, Nat.mul_succ] <;> omega

theorem weighted_rows_404 (rows : List (List Nat))
    (level : ∀ r ∈ rows, r.length = 18 ∧ r.sum = 7260 ∧ ∀ x ∈ r, x ≤ 405) :
    6 * rows.length ≤ (rows.map (occurrences 404)).sum +
      2 * (rows.map (occurrences 405)).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    obtain ⟨hl,hs,hc⟩ := level r (by simp)
    have hr := order18_weighted_exact_404 r hl hs hc
    have ht := ih fun s h => level s (by simp [h])
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    omega

theorem marked_404_pairs (rows : List (List Nat)) (pairs : List (Bool × Bool))
    (level : ∀ r ∈ rows, r.length = 18 ∧ r.sum = 7260 ∧ ∀ x ∈ r, x ≤ 405)
    (handshake : (rows.map (occurrences 404)).sum = markedPairIncidences pairs) :
    6 * rows.length ≤ 2 * pairs.length + 2 * (rows.map (occurrences 405)).sum := by
  have h := weighted_rows_404 rows level
  have h' := markedPairIncidences_le pairs
  omega

theorem fourteen_404_pairs (rows : List (List Nat)) (pairs : List (Bool × Bool))
    (seven : 7 ≤ rows.length)
    (level : ∀ r ∈ rows, r.length = 18 ∧ r.sum = 7260 ∧ ∀ x ∈ r, x ≤ 405)
    (single : (rows.map (occurrences 405)).sum ≤ rows.length)
    (handshake : (rows.map (occurrences 404)).sum = markedPairIncidences pairs) :
    14 ≤ pairs.length := by
  have h := marked_404_pairs rows pairs level handshake
  omega

theorem twentyone_404_pairs (rows : List (List Nat)) (pairs : List (Bool × Bool))
    (seven : 7 ≤ rows.length)
    (level : ∀ r ∈ rows, r.length = 18 ∧ r.sum = 7260 ∧ ∀ x ∈ r, x ≤ 405)
    (zero : (rows.map (occurrences 405)).sum = 0)
    (handshake : (rows.map (occurrences 404)).sum = markedPairIncidences pairs) :
    21 ≤ pairs.length := by
  have h := marked_404_pairs rows pairs level handshake
  omega

end FleetHelpers.RepeatedDeletion

#print axioms FleetHelpers.RepeatedDeletion.marked_404_pairs
#print axioms FleetHelpers.RepeatedDeletion.fourteen_404_pairs
#print axioms FleetHelpers.RepeatedDeletion.twentyone_404_pairs
#print axioms FleetHelpers.RepeatedDeletion.order17_weighted_exact_333
