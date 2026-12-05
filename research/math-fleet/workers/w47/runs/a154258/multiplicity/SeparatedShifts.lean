module

public import FibonacciBounds
public import Mathlib.Data.Nat.Fib.Basic

public section
namespace A154258.Multiplicity

/-- A Fibonacci square below its double-index Fibonacci threshold fits wholly
inside the gap to the linear Fibonacci number two indices later. -/
theorem shift_lt_next_linear {s t u : ℕ} (ht : 2*t+1 ≤ s) (hs : s+2 ≤ u) :
    Nat.fib s + Nat.fib t^2 < Nat.fib u := by
  exact Core.shift_lt_next (f := Nat.fib) (fun h => Nat.fib_mono h)
    (fun _ => Nat.fib_add_two) Nat.fib_two_mul_add_one
    (fun n => Nat.fib_pos.mpr (Nat.succ_pos n)) ht hs

/-- On a separated rectangle, equality of admissible Fibonacci shifts forces
equality of both indices, so distinct triples at the same total use distinct primes. -/
theorem separated_shift_injective {s t u v : ℕ}
    (hst : 2*t+1 ≤ s) (huv : 2*v+1 ≤ u)
    (hsu : s=u ∨ s+2≤u ∨ u+2≤s) (ht : 2≤t) (hv : 2≤v)
    (heq : Nat.fib s + Nat.fib t^2 = Nat.fib u + Nat.fib v^2) :
    s=u ∧ t=v := by
  exact Core.equal_pair_of_separated_shifts (f := Nat.fib)
    (fun a b => shift_lt_next_linear a b)
    (fun ha hab => (Nat.fib_lt_fib ha).mpr hab) hst huv hsu ht hv heq

end A154258.Multiplicity

#print axioms A154258.Multiplicity.shift_lt_next_linear
#print axioms A154258.Multiplicity.separated_shift_injective
