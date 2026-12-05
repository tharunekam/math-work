import Init

/-! Packed finite western-edge rows for the singleton Rule 30 orbit.
A return certificate checks the lower p-step match, the full 2p-step match,
and the differing p-phase at the final coordinate. -/

namespace W51.Gap16Packed

def advance (mask row : Nat) : Nat :=
  ((row <<< 2) ^^^ ((row <<< 1) ||| row)) &&& mask

def ticks (mask : Nat) : Nat → Nat → Nat
  | 0, row => row
  | n+1, row => ticks mask n (advance mask row)

def verifies (spacing age time : Nat) : Bool :=
  let high := 1 <<< age
  let mask := (high <<< 1) - 1
  let first := ticks mask time 1
  let second := ticks mask spacing first
  let third := ticks mask spacing second
  (first % high == second % high) && (first == third) &&
    (first.testBit age != second.testBit age)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem four : verifies 4 29 31 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6500000 in
theorem eight : verifies 8 400 501 = true := by decide +kernel

#print axioms four
#print axioms eight

end W51.Gap16Packed
