import Lean

namespace SignedFifteenFourRow

theorem tight_destination (a b c d : Nat) (budget : a + b + c + d ≤ 3) :
    a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by
  omega

def equalityRows : List (List Nat) :=
  [[4,5,5,5,5,5,5,5,5,5,5,5,5,6],
   [4,4,5,5,5,5,5,5,5,5,5,5,5,6],
   [3,5,5,5,5,5,5,5,5,5,5,5,5,5],
   [4,4,4,5,5,5,5,5,5,5,5,5,5,6],
   [3,4,4,4,5,5,5,5,5,5,5,5,6,6],
   [4,4,4,4,4,4,5,5,5,5,5,6,6,6],
   [4,4,4,4,4,5,5,5,5,5,5,5,5,7]]

theorem three_row_roster :
    equalityRows.filter (fun rows => rows.contains 3) =
      [[3,5,5,5,5,5,5,5,5,5,5,5,5,5],
       [3,4,4,4,5,5,5,5,5,5,5,5,6,6]] := by
  decide

theorem six_row_supply (k m : Int) (nonneg : 0 ≤ k) (capacity : k ≤ 4)
    (supply : k + 3 * (14 - m) + m - 4 + 4 = 24) :
    (k = 0 ∧ m = 9) ∨ (k = 2 ∧ m = 10) ∨ (k = 4 ∧ m = 11) := by
  omega

theorem six_row_supply_after_marked_checks (k m : Int) (nonneg : 0 ≤ k)
    (capacity : k ≤ 4) (supply : k + 3 * (14 - m) + m - 4 + 4 = 24)
    (excluded : k ≠ 4) :
    (k = 0 ∧ m = 9) ∨ (k = 2 ∧ m = 10) := by
  omega

theorem six_tight_fives (nonTight : Nat) (capacity : 2 * nonTight + 1 ≤ 15) :
    6 ≤ 13 - nonTight := by
  omega

end SignedFifteenFourRow
