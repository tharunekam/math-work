module
prelude
public import CoreShell32AllWitnesses
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section
namespace A154258.CoreShell32

theorem pair_is_natFib (n : Nat) : fibPair n = (Nat.fib n, Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((fibPair n).2, (fibPair n).1+(fibPair n).2) = (Nat.fib (n+1), Nat.fib (n+2))
    rw [ih, Nat.fib_add_two]

theorem fib_is_natFib (n : Nat) : Fib n = Nat.fib n := congrArg Prod.fst (pair_is_natFib n)

theorem every_eligible_natFib_pair {i j : Nat} (h : Eligible i j) :
    ∃ slot s t, slot<1433 ∧ p slot≠root*root ∧ 3≤p slot ∧ p slot%2=1 ∧
    1<s ∧ s<702 ∧ 1<t ∧ t<702 ∧ (Nat.fib s%2=1 ∨ Nat.fib t%2=1) ∧
    p slot+Nat.fib s+Nat.fib t*Nat.fib t=root*root+Nat.fib i+Nat.fib j*Nat.fib j := by
  simpa only [Witness, fib_is_natFib] using every_eligible_pair h

#print axioms every_eligible_natFib_pair
end A154258.CoreShell32
