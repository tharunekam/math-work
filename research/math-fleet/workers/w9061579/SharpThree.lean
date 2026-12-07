import Init

namespace A087597

/-- The input word is little-endian; d is the digit immediately to its right. -/
def gap (a b : Nat) : Nat := (a - b) + (b - a)

def residue3 (d x : Nat) : Nat :=
  let u := x % 10
  let v := (x / 10) % 10
  let w := (x / 100) % 10
  (gap d u + 10 * gap u v + 100 * gap v w) % 125

/-- The eight possible padded words for a fixed input residue modulo 125. -/
def images3 (d a : Nat) : List Nat :=
  (List.range 8).map fun j => residue3 d (a + 125 * j)

/-- The two exceptions are the only triples of multiplicity five. -/
def cap3 (d a b : Nat) : Nat :=
  if ((d == 0 && a == 25) || (d == 9 && a == 99)) && b == 25 then 5 else 4

private def row3 (d a : Nat) : Bool :=
  let xs := images3 d a
  xs.all fun b => decide (xs.count b ≤ cap3 d a b)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem all_rows3 : (List.range 10).all
    (fun d => (List.range 125).all (row3 d)) = true := by decide

theorem sharp_three_digit_bound {d a : Nat} (hd : d < 10) (ha : a < 125)
    (b : Nat) : (images3 d a).count b ≤ cap3 d a b := by
  have h₁ := List.all_eq_true.mp all_rows3 d (List.mem_range.mpr hd)
  have h₂ := List.all_eq_true.mp h₁ a (List.mem_range.mpr ha)
  by_cases hb : b ∈ images3 d a
  · exact of_decide_eq_true (List.all_eq_true.mp h₂ b hb)
  · rw [List.count_eq_zero_of_not_mem hb]
    exact Nat.zero_le _

theorem three_digit_bound {d a : Nat} (hd : d < 10) (ha : a < 125)
    (b : Nat) : (images3 d a).count b ≤ 5 := by
  apply Nat.le_trans (sharp_three_digit_bound hd ha b)
  unfold cap3
  split <;> decide

theorem first_exception : (images3 0 25).count 25 = 5 := by decide
theorem second_exception : (images3 9 99).count 25 = 5 := by decide

#print axioms sharp_three_digit_bound
#print axioms three_digit_bound
#print axioms first_exception
#print axioms second_exception

end A087597
