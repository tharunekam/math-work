import Mathlib

namespace FleetHelpers.OccupancyStabilizerPair

/-- Swap the first unequal pair of a list of matched label pairs.
Unmatched labels are not part of the list. -/
def firstSplitSwap {α : Type*} [DecidableEq α] :
    List (α × α) → List (α × α)
  | [] => []
  | (a,b) :: xs => if a = b then (a,b) :: firstSplitSwap xs else (b,a) :: xs

theorem firstSplitSwap_involutive {α : Type*} [DecidableEq α]
    (xs : List (α × α)) : firstSplitSwap (firstSplitSwap xs) = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    by_cases h : a = b
    · simp [firstSplitSwap, h, ih]
    · have h' : b ≠ a := Ne.symm h
      simp [firstSplitSwap, h, h']

theorem firstSplitSwap_fixed {α : Type*} [DecidableEq α]
    (xs : List (α × α)) :
    firstSplitSwap xs = xs ↔ ∀ p ∈ xs, p.1 = p.2 := by
  induction xs with
  | nil => simp [firstSplitSwap]
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    by_cases h : a = b
    · subst b
      simp [firstSplitSwap, ih]
    · have h' : b ≠ a := Ne.symm h
      simp [firstSplitSwap, h, h']

theorem firstSplitSwap_length {α : Type*} [DecidableEq α]
    (xs : List (α × α)) : (firstSplitSwap xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    by_cases h : a = b <;> simp [firstSplitSwap, h, ih]

/-- Each class contributes total words T, fixed words F and two-cycles P.
For two ordered classes the first split is in the first class, or the
first class is fixed and the split is in the second. -/
theorem pair_count_step (T F P U G Q : ℕ)
    (h : 2*P + F = T) (h' : 2*Q + G = U) :
    2*(P*U + F*Q) + F*G = T*U := by
  calc
    _ = (2*P)*U + F*(2*Q+G) := by ring
    _ = (2*P)*U + F*U := by rw [h']
    _ = (2*P+F)*U := by ring
    _ = T*U := by rw [h]

end FleetHelpers.OccupancyStabilizerPair
