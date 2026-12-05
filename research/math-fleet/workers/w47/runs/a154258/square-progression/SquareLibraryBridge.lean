module
public import FiftyBase
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Prime.Defs
@[expose] public section
namespace A154258.SquareProgression
theorem standard_pair (n : Nat) : FiftyCore.fibPair n=(Nat.fib n,Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [FiftyCore.fibPair,ih]
    change (Nat.fib (n+1),Nat.fib n+Nat.fib (n+1)) = (Nat.fib (n+1),Nat.fib (n+2))
    rw [Nat.fib_add_two]

theorem standard_prime (p : Nat) :
    p.Prime ↔ 2≤p ∧ ∀ a b : Nat, a*b=p → a=1 ∨ b=1 := by
  constructor
  · intro hp
    refine ⟨hp.two_le,?_⟩
    intro a b he
    simpa only [Nat.isUnit_iff] using hp.isUnit_or_isUnit he.symm
  · rintro ⟨hp,hfac⟩
    refine Nat.prime_def.mpr ⟨hp,?_⟩
    rintro a ⟨b,he⟩
    rcases hfac a b he.symm with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa only [h,Nat.mul_one] using he.symm)
end A154258.SquareProgression
#print axioms A154258.SquareProgression.standard_pair
#print axioms A154258.SquareProgression.standard_prime
