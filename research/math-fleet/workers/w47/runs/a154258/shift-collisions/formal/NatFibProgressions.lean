import Mathlib.Data.Nat.Prime.Defs
import NatFibCollision
import CollisionProgressions

namespace A154258.NatFibProgressions

open A154258.FiftyCore A154258.CollisionProgressions

theorem standard (n : Nat) : (fibPair n).1=Nat.fib n :=
  (fibPair_first n).trans (NatFibCollision.fib_eq n)

theorem value_standard (s t : Nat) : value s t=Nat.fib s+Nat.fib t^2 := by
  unfold value
  rw [standard,standard]

/-- On either indicated progression the ordered admissible Fibonacci indices are unique for each odd prime. -/
theorem unique {n p s t b u : Nat} (hp : p.Prime) (ho : Odd p)
    (prog : n%5193801690=4217622774 ∨ n%78265218570=62072857311)
    (hs : 2≤s) (ht : 2≤t) (hb : 2≤b) (hu : 2≤u)
    (ad : Nat.fib s%2=1 ∨ Nat.fib t%2=1) (bd : Nat.fib b%2=1 ∨ Nat.fib u%2=1)
    (one : p+Nat.fib s+Nat.fib t^2=n) (two : p+Nat.fib b+Nat.fib u^2=n) : s=b ∧ t=u := by
  have hp2 : 2<p := by
    obtain ⟨j,hj⟩ := ho
    have h := hp.two_le
    omega
  have prime {q : Nat} (hq : 1<q) (hd : q∣p) : q=p := by
    rcases (Nat.prime_def.mp hp).2 q hd with h|h
    · omega
    · exact h
  apply both_progressions prog hp2 (fun q h d => prime h d) hs ht hb hu
  · simpa only [standard] using ad
  · simpa only [standard] using bd
  · simpa only [value_standard,Nat.add_assoc] using one
  · simpa only [value_standard,Nat.add_assoc] using two

#print axioms standard
#print axioms unique
end A154258.NatFibProgressions
