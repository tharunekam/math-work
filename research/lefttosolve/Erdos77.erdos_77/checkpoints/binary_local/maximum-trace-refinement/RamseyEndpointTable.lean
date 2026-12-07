prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace Erdos77EndpointTable

def rising (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n+k)*rising n k

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*factorial k

def endpointCost (n t : Nat) : Nat :=
  (rising (n-t+1) t/factorial t) * (rising (n+1) t/factorial t)

def costFits (t l u : Nat) : Prop :=
  (t+1)*(u+endpointCost u t)≤2*2^((l-2)/2)

instance (t l u : Nat) : Decidable (costFits t l u) := inferInstanceAs (Decidable (_≤_))

private def checkRows (test : Nat→Bool) : Nat→Bool
  | 0 => true
  | n+1 => checkRows test n && test n

private theorem lookup {test : Nat→Bool} {n i : Nat} (all : checkRows test n=true) (inside : i<n) :
    test i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change checkRows test n && test n = true at all
    have pieces := Bool.and_eq_true_iff.mp all
    by_cases same : i=n
    · exact same ▸ pieces.2
    · exact ih pieces.1 (by omega)

theorem two_initial_rows : costFits 1 25 39 ∧ costFits 1 40 49 := by decide

set_option exponentiation.threshold 2000 in
set_option maxRecDepth 10000 in
theorem remaining_rows (t : Nat) (low : 2≤t) (high : t<18) :
    costFits t (25*t) (25*t+24) := by
  let test := fun j : Nat => decide (j<2 ∨ costFits j (25*j) (25*j+24))
  have table : checkRows test 18=true := by decide
  have good : decide (t<2 ∨ costFits t (25*t) (25*t+24)) = true := lookup table high
  exact (of_decide_eq_true good).resolve_left (by omega)

end Erdos77EndpointTable

#print axioms Erdos77EndpointTable.two_initial_rows
#print axioms Erdos77EndpointTable.remaining_rows
