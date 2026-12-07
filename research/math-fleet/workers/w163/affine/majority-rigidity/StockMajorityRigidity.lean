import Lean

namespace W163.MajorityRigidity

set_option maxHeartbeats 2000000

def killsPair (p q : Bool) : Bool := !p && !q

def parity4 (a b c d : Bool) : Bool := ((a ^^ b) ^^ c) ^^ d

theorem faceNormalParity (p q r : Bool) :
    parity4 (killsPair p q) (killsPair p r) (killsPair q r)
      (killsPair (p ^^ q) (p ^^ r)) = ((p ^^ q) ^^ r) := by
  cases p <;> cases q <;> cases r <;> decide

theorem fiveOmissions (a b c d e : Bool) :
    parity4 b c d e = false ∧ parity4 a c d e = false ∧
    parity4 a b d e = false ∧ parity4 a b c e = false ∧
    parity4 a b c d = false → a = b ∧ b = c ∧ c = d ∧ d = e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem halfParity (a b : Bool) : (a ^^ b) = false → a = b := by
  cases a <;> cases b <;> decide

def choose3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

def occupancyLower : Nat → Nat
  | 5 => 2
  | 6 => 6
  | 7 => 16
  | 8 => 32
  | _ => 0

theorem occupancyCountBound (a b : Nat) (ha : a ≤ 4) (hb : b ≤ 4) :
    occupancyLower (a+b) ≤ a * choose3 b + b * choose3 a := by
  have ha' : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  have hb' : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
  rcases ha' with h | h | h | h | h <;>
    rcases hb' with k | k | k | k | k <;> subst a <;> subst b <;> decide

theorem occupancyLinearBound (j : Nat) (hj : j ≤ 8) :
    2 * (j-4) ≤ occupancyLower j := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h <;> subst j <;> decide

theorem occupancyDiscreteConvex (j : Nat) (hj : j ≤ 6) :
    2 * occupancyLower (j+1) ≤ occupancyLower j + occupancyLower (j+2) := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases h with h | h | h | h | h | h | h <;> subst j <;> decide

#print axioms faceNormalParity
#print axioms fiveOmissions
#print axioms halfParity
#print axioms occupancyCountBound
#print axioms occupancyLinearBound
#print axioms occupancyDiscreteConvex
end W163.MajorityRigidity
