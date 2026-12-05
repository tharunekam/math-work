module

public import CorePrefix
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Ring.Parity

public section

namespace A154258.Bits.Core

/-- The two adjacent entries computed in the certificate are the ordinary Fibonacci numbers. -/
theorem fibPair_eq (n : Nat) : fibPair n = (Nat.fib n, Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fibPair, ih]
    change (Nat.fib (n+1), Nat.fib n + Nat.fib (n+1)) = (Nat.fib (n+1), Nat.fib (n+2))
    rw [Nat.fib_add_two]

theorem prime_iff_unit_factors (p : Nat) :
    p.Prime ↔ 2 ≤ p ∧ ∀ a b : Nat, a*b=p → a=1 ∨ b=1 := by
  constructor
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro a b he
    simpa only [Nat.isUnit_iff] using hp.isUnit_or_isUnit he.symm
  · rintro ⟨hp,hfac⟩
    refine Nat.prime_def.mpr ⟨hp, ?_⟩
    rintro a ⟨b, he⟩
    rcases hfac a b he.symm with ha | hb
    · exact Or.inl ha
    · exact Or.inr (by simpa only [hb, Nat.mul_one] using he.symm)

/-- The kernel-only certificate predicate is equivalent to every condition of the registered
A154258 representation. Applying this theorem reuses any checked interval certificate. -/
theorem represents_iff_upstream (n : Nat) : Represents n ↔
    ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n := by
  constructor
  · rintro ⟨p,s,t,hp,hfac,ho,hs,ht,hst,he⟩
    refine ⟨p,s,t,(prime_iff_unit_factors p).2 ⟨hp,hfac⟩,Nat.odd_iff.mpr ho,hs,ht,?_,?_⟩
    · simpa only [fibPair_eq, Nat.odd_iff] using hst
    · simpa only [fibPair_eq] using he
  · rintro ⟨p,s,t,hp,ho,hs,ht,hst,he⟩
    obtain ⟨h2,hfac⟩ := (prime_iff_unit_factors p).1 hp
    refine ⟨p,s,t,h2,hfac,Nat.odd_iff.mp ho,hs,ht,?_,?_⟩
    · simpa only [fibPair_eq, Nat.odd_iff] using hst
    · simpa only [fibPair_eq] using he

end A154258.Bits.Core

#print axioms A154258.Bits.Core.fibPair_eq
#print axioms A154258.Bits.Core.prime_iff_unit_factors
#print axioms A154258.Bits.Core.represents_iff_upstream
