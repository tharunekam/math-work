import Init

/-! Explicit finite-support lower bound for the black-run deadline.
The observed column has coordinate 44. At age t, packed index i represents
coordinate i−t. The origin moves one site west per tick to retain the
entire finite support under the unclamped two-sided Rule 30 recurrence. -/

namespace W51.ShieldWitness

def initial : Nat := 0x1f9e755555555554

def next (w : Nat) : Nat := (w <<< 2) ^^^ ((w <<< 1) ||| w)

def row : Nat → Nat
  | 0 => initial
  | t+1 => next (row t)

def east (t : Nat) : Nat := (row t >>> (45+t)) % 1024

theorem center_black : ∀ t : Fin 44, (row t.val).testBit (44+t.val) = true := by decide +kernel

theorem before_deadline : east 43 = 426 := by decide +kernel

theorem at_deadline : east 44 = 682 := by decide +kernel

#print axioms center_black
#print axioms before_deadline
#print axioms at_deadline
end W51.ShieldWitness
