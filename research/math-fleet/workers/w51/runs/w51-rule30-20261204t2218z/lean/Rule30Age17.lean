import FormalConjectures.Other.Rule30

/-! Finite certificate for the age-seven restart with the alternating center
word 01. Coordinates are physical. Offset zero is absolute age seven. -/

namespace W51.Rule30Age17

def wall (s : ℕ) : Bool := decide (s % 2 = 1)

/-- On the nonnegative half of the singleton row at age seven, exactly
coordinates two through seven are black. -/
def eastInitial (j : ℕ) : Bool := decide (2 ≤ j ∧ j ≤ 7)

private theorem zero_right_of_cone (t : ℕ) (i : ℤ) (hi : (t : ℤ) < i) :
    Rule30.state t i = false := by
  induction t generalizing i with
  | zero =>
    have hn : i ≠ 0 := by omega
    simp [Rule30.state, hn]
  | succ t ih =>
    change xor (Rule30.state t (i - 1))
      (Rule30.state t i || Rule30.state t (i + 1)) = false
    rw [ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)] <;> rfl

theorem east_initial_exact (j : ℕ) : eastInitial j = Rule30.state 7 (j : ℤ) := by
  by_cases h : j ≤ 7
  · interval_cases j <;> decide
  · rw [zero_right_of_cone 7 (j : ℤ) (by omega)]
    simp [eastInitial, h]

/-- Rule 30 on the positive half, updated with the prescribed center. -/
def driven : ℕ → ℕ → Bool
  | 0 => eastInitial
  | s + 1 => fun
    | 0 => wall (s + 1)
    | j + 1 => xor (driven s j) (driven s (j + 1) || driven s (j + 2))

/-- Column at western depth d, reconstructed from the driven east and wall.
Depth zero is the center. The recurrence solves the update for its left bit. -/
def recovered : ℕ → ℕ → Bool
  | 0 => wall
  | 1 => fun s => xor (wall (s + 1)) (wall s || driven s 1)
  | d + 2 => fun s => xor (recovered (d + 1) (s + 1))
      (recovered (d + 1) s || recovered d s)

set_option maxHeartbeats 8000000 in
theorem forced_east_trace :
    (List.range 10).map (fun s => driven s 1) =
      [false, true, false, false, false, true, false, false, true, true] := by
  decide

set_option maxHeartbeats 8000000 in
theorem first_exterior_one :
    recovered 8 0 = false ∧ recovered 9 0 = false ∧ recovered 10 0 = true := by
  decide

/-- Bit k in w fills physical site k-7. Every choice of the seven west
bits is represented once. Sites strictly west of -7 are white. -/
def restart (w : Fin 128) (i : ℤ) : Bool :=
  if i < 0 then
    if -7 ≤ i then w.val.testBit (i + 7).toNat else false
  else eastInitial i.toNat

/-- Direct use of the canonical two-sided update, with a freely chosen
seven-bit western filling and the fixed age-seven eastern row. -/
def orbit (w : Fin 128) : ℕ → ℤ → Bool
  | 0 => restart w
  | s + 1 => Rule30.step (orbit w s)

/-- The temporal center prefix of length n, starting at absolute age 7. -/
def centerPrefix (w : Fin 128) (n : ℕ) : List Bool :=
  (List.range n).map (fun s => orbit w s 0)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 32000000 in
/-- Every western filling has disagreed at least once by absolute age 17. -/
theorem every_filling_fails_by_seventeen :
    ∀ w : Fin 128, centerPrefix w 11 ≠ (List.range 11).map wall := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
/-- The filling with black west sites -7,-5,-3,-1 attains the bound.
Its first mismatch against the wall is the bit at absolute age 17. -/
theorem sharp_filling :
    centerPrefix 85 10 = (List.range 10).map wall ∧ orbit 85 10 0 ≠ wall 10 := by
  decide

set_option maxHeartbeats 8000000 in
theorem actual_first_failure :
    Rule30.centerColumn 7 = wall 0 ∧ Rule30.centerColumn 8 = wall 1 ∧
      Rule30.centerColumn 9 ≠ wall 2 := by
  decide

end W51.Rule30Age17
