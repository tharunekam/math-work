module
prelude
public import CorePrefix

@[expose] public section
namespace A154258.Bits.Multiplicity.Frontier

abbrev f (s : Nat) := (Core.fibPair s).1

def rough (divisors : List Nat) (p : Nat) : Bool :=
  divisors.all fun d => decide (d ≤ 1 ∨ d = p ∨ p % d ≠ 0)

def allows (n : Nat) (divisors : List Nat) (s t : Nat) (xs : List Nat) : Bool :=
  let p := n - (f s + f t ^ 2)
  if 1<s ∧ 1<t ∧ (f s % 2 = 1 ∨ f t % 2 = 1) ∧ 1<p ∧ p % 2 = 1 ∧ rough divisors p = true then
    decide (p ∈ xs)
  else true

def checkBox (n S T : Nat) (divisors : List Nat) (xs : List Nat) : Bool :=
  (List.range S).all fun s => (List.range T).all fun t => allows n divisors s t xs

end A154258.Bits.Multiplicity.Frontier
