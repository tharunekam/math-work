import Mathlib
import Std.Tactic.BVDecide.LRAT.Checker

/-! Canonical finite cube edge slots and geometric two-face slots. These definitions
are shared by the prefix-counter and incidence encodings; importing them does not
run any particular finite SAT proof. -/

namespace MathFleet.W58.CubeSat

def edges (n : Nat) := n * 2 ^ (n - 1)
def edge (n i x : Nat) := i * 2 ^ (n - 1) + x % 2^i + (x / 2^(i+1)) * 2^i

def face (n i j x : Nat) : List Nat :=
  [edge n i x, edge n j x, edge n j (x+2^i), edge n i (x+2^j)]

def legal (n i j x : Nat) : Bool :=
  decide (i < j ∧ j < n ∧ x < 2^n) && !x.testBit i && !x.testBit j

#print axioms edges
#print axioms face
#print axioms legal

end MathFleet.W58.CubeSat
