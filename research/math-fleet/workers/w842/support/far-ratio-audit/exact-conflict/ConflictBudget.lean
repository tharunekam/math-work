import Mathlib

namespace Erickson.ExactConflict

/-- The order parameter is q=74+x. These polynomials avoid Nat subtraction. -/
def num (x : Nat) : Nat :=
  (30*x+3108)^2 * (72*x^2+12390*x+532504)^2

def den (x : Nat) : Nat :=
  2*((6*x+518)*(6*x+517))^3

def difference (x : Nat) : Nat :=
  14744072355840 * x ^ 10 +
  13014976991514624 * x ^ 9 +
  5167372676111520768 * x ^ 8 +
  1215195482328045871104 * x ^ 7 +
  187452438998022021415680 * x ^ 6 +
  19819089680200476781222656 * x ^ 5 +
  1454531640278947505642495232 * x ^ 4 +
  73167769083581982599726078208 * x ^ 3 +
  2414371547144043611533557566208 * x ^ 2 +
  47191857072704381880896929682688 * x ^ 1 +
  414924322366211264086850600622336

/-- Polynomial certificate for the exact collision expectation. -/
theorem cross_identity (x : Nat) :
    num (x+1)*den x + difference x = num x*den (x+1) := by
  unfold num den difference
  ring

theorem step (x : Nat) :
    num (x+1)*den x ≤ num x*den (x+1) := by
  rw [← cross_identity]
  omega

theorem denominator_pos (x : Nat) : 0 < den x := by
  unfold den
  positivity

end Erickson.ExactConflict

#print axioms Erickson.ExactConflict.cross_identity
#print axioms Erickson.ExactConflict.step
#print axioms Erickson.ExactConflict.denominator_pos
