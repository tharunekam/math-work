import SevenProfiles
import NatFibProgressions

namespace A154258.SevenProfiles
open A154258.CollisionProgressions

theorem unique_prime_indices {n p s t b u : Nat} (hp : p.Prime) (ho : Odd p)
    (prog : n%179096610=98400744 ∨ n%91092620514=65570944797)
    (hs : 2≤s) (ht : 2≤t) (hb : 2≤b) (hu : 2≤u)
    (ad : Nat.fib s%2=1 ∨ Nat.fib t%2=1) (bd : Nat.fib b%2=1 ∨ Nat.fib u%2=1)
    (one : p+Nat.fib s+Nat.fib t^2=n) (two : p+Nat.fib b+Nat.fib u^2=n) : s=b ∧ t=u := by
  have hp2 : 2<p := by
    obtain ⟨j,hj⟩ := ho
    have h := hp.two_le
    omega
  have hprime (q : Nat) (gt : 1<q) (hd : q∣p) : q=p := by
    rcases (Nat.prime_def.mp hp).2 q hd with h|h
    · omega
    · exact h
  have had : CollisionClassification.admissible s t := by
    simpa only [CollisionClassification.admissible,NatFibCollision.fib_eq] using ad
  have hbd : CollisionClassification.admissible b u := by
    simpa only [CollisionClassification.admissible,NatFibCollision.fib_eq] using bd
  have eq₁ : p+value s t=n := by simpa only [NatFibProgressions.value_standard,Nat.add_assoc] using one
  have eq₂ : p+value b u=n := by simpa only [NatFibProgressions.value_standard,Nat.add_assoc] using two
  rcases prog with e|o
  · exact unique_on_progression even_small even_large (by decide) e hp2 hprime hs ht hb hu had hbd eq₁ eq₂
  · exact unique_on_progression odd_small odd_large (by decide) o hp2 hprime hs ht hb hu had hbd eq₁ eq₂

end A154258.SevenProfiles
#print axioms A154258.SevenProfiles.unique_prime_indices
