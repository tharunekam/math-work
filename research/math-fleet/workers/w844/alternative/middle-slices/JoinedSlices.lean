import PrefixSlices
import RowEvents

/-! Integrate both signs of a special-leaf sum in a single pass over the mask. -/

namespace W844.JoinedSlices
open W844.RowEvents W844.PrefixSlices

abbrev Event := ℕ × ℤ

def mergeEvents : ℕ → List Event → List Event → List Event
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x :: xs, [] => x :: xs
  | n+1, x :: xs, y :: ys =>
    if x.1 ≤ y.1 then x :: mergeEvents n xs (y :: ys)
    else y :: mergeEvents n (x :: xs) ys

theorem prefix_append (P : ℕ → ℤ) (xs ys : List Event) :
    prefixSum P (xs ++ ys) = prefixSum P xs + prefixSum P ys := by
  induction xs with
  | nil => simp [prefixSum]
  | cons x xs ih =>
    obtain ⟨q,c⟩ := x
    simp [prefixSum, ih, add_assoc]

theorem prefix_merge (P : ℕ → ℤ) (fuel : ℕ) (xs ys : List Event) :
    prefixSum P (mergeEvents fuel xs ys) = prefixSum P xs + prefixSum P ys := by
  induction fuel generalizing xs ys with
  | zero => exact prefix_append P xs ys
  | succ n ih =>
    cases xs with
    | nil => simp [mergeEvents, prefixSum]
    | cons x xs =>
      rcases x with ⟨q,c⟩
      cases ys with
      | nil => simp [mergeEvents, prefixSum]
      | cons y ys =>
        rcases y with ⟨r,d⟩
        by_cases h : q ≤ r
        · simp [mergeEvents, h, prefixSum, ih, add_assoc]
        · simp [mergeEvents, h, prefixSum, ih] <;> ring

theorem constant_events (P : ℕ → ℤ) (c : ℤ) (xs : List ℕ) :
    prefixSum P (xs.map (fun x => (x,c))) = c * (xs.map P).sum := by
  induction xs with
  | nil => simp [prefixSum]
  | cons x xs ih => simp [prefixSum, ih, mul_add]

variable (chunk : ℕ → ℕ → ℕ) (limit : ℕ)
variable (spec : ∀ mask n, n ≤ limit → chunk mask n = rank mask n)

/-- Only count a disjoint slice when the two endpoints are within its certified extent. -/
def difference (mask a b : ℕ) : ℤ :=
  if a ≤ b ∧ b ≤ limit then (chunk (mask >>> a) (b-a) : ℤ)
  else (chunk mask b : ℤ) - chunk mask a

include spec in
theorem difference_eq (mask a b : ℕ) :
    difference chunk limit mask a b = (chunk mask b : ℤ) - chunk mask a := by
  by_cases h : a ≤ b ∧ b ≤ limit
  · rw [difference, if_pos h]
    have add := advance_correct chunk limit spec mask a b (chunk mask a) rfl
    simp only [advance, if_pos h] at add
    have castAdd := congrArg (fun n : ℕ => (n : ℤ)) add
    push_cast at castAdd
    omega
  · simp [difference, h]

/-- A zero net coefficient bypasses the population count on the entire current interval. -/
def integrate (mask : ℕ) : List Event → ℕ → ℤ → ℤ
  | [], _, _ => 0
  | (finish,delta) :: rest, start, active =>
    (if active = 0 then 0 else active * difference chunk limit mask start finish) +
    integrate mask rest finish (active-delta)

include spec in
theorem integrate_eq (mask : ℕ) (events : List Event) (start : ℕ) (active : ℤ) :
    integrate chunk limit mask events start active =
      W844.RowEvents.sweep (fun q => (chunk mask q : ℤ)) start active events := by
  induction events generalizing start active with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨q,c⟩ := e
    simp only [integrate, W844.RowEvents.sweep]
    rw [ih]
    by_cases h : active = 0 <;> simp [h, difference_eq chunk limit spec]

def signedEvents (width : ℕ) (whole : ℤ) (positive negative : List ℕ) : List Event :=
  mergeEvents (positive.length + negative.length)
    (positive.map (fun q => (q,1))) (negative.map (fun q => (q,-1))) ++ [(width,whole)]

def joined (mask width : ℕ) (whole : ℤ) (positive negative : List ℕ) : ℤ :=
  let events := signedEvents width whole positive negative
  integrate chunk limit mask events 0 (total events)

include spec in
theorem joined_correct (mask width : ℕ) (whole : ℤ) (positive negative : List ℕ)
    (zero : chunk mask 0 = 0) :
    joined chunk limit mask width whole positive negative =
      whole * (chunk mask width : ℤ) +
        (positive.map (fun q => (chunk mask q : ℤ))).sum -
        (negative.map (fun q => (chunk mask q : ℤ))).sum := by
  let P : ℕ → ℤ := fun q => (chunk mask q : ℤ)
  have p0 : P 0 = 0 := by simp [P,zero]
  unfold joined
  rw [integrate_eq chunk limit spec]
  change W844.RowEvents.sweep P 0 _ _ = _
  rw [from_zero P p0]
  unfold signedEvents
  rw [prefix_append, prefix_merge, constant_events, constant_events]
  simp [prefixSum,P] <;> ring


theorem cast_sum (f : ℕ → ℕ) (xs : List ℕ) :
    (xs.map (fun n => (f n : ℤ))).sum = ((xs.map f).sum : ℤ) := by
  induction xs with
  | nil => simp
  | cons n xs ih => simp [ih]

theorem reversed_sum (mask : ℕ) (project : ℕ → ℕ) (xs : List ℕ) :
    ((xs.reverse.map project).map (fun q => (chunk mask q : ℤ))).sum =
      ((xs.map (fun n => chunk mask (project n))).sum : ℤ) := by
  simp only [List.map_reverse, List.sum_reverse, List.map_map]
  exact cast_sum (fun n => chunk mask (project n)) xs

/-- Replace the two calls of the donor's weighted rank sweep, for any input ordering. -/
include spec in
theorem joined_weighted (mask width positiveCount negativeCount : ℕ)
    (project : ℕ → ℕ) (positive negative : List ℕ) (zero : chunk mask 0 = 0) :
    joined chunk limit mask width ((positiveCount : ℤ) - negativeCount)
      (positive.reverse.map project) (negative.reverse.map project) =
      (weighted chunk limit mask width positiveCount project positive : ℤ) -
        weighted chunk limit mask width negativeCount project negative := by
  rw [joined_correct chunk limit spec _ _ _ _ _ zero,
      weighted_correct chunk limit spec mask width positiveCount project positive,
      weighted_correct chunk limit spec mask width negativeCount project negative,
      reversed_sum chunk, reversed_sum chunk]
  push_cast
  ring

/-- Equal prefix endpoints cancel in the joined stream, while the full-segment coefficient is negative. -/
theorem mixed_window : joined rank 36 24458471199 36 (-3)
    [2,7,7,19,31] [3,7,19,20,29] = -70 := by decide +kernel

/-- Unordered requests and endpoints beyond the local fast path retain their full-rank meaning. -/
theorem unsorted_window : joined rank 24 5475216 24 2
    [17,1,42,5] [14,9,4,31] = 20 := by decide +kernel

#print axioms mixed_window
#print axioms unsorted_window
#print axioms joined_weighted

#print axioms prefix_merge
#print axioms difference_eq
#print axioms integrate_eq
#print axioms joined_correct

end W844.JoinedSlices
