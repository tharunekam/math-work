import Mathlib.Data.Set.Card
import NatFibProgressions

namespace A154258.NatFibPrimeCount

/-- The conjunction in the upstream A154258 statement, with the same index order and oddness predicates. -/
def representations (n : Nat) : Set (Nat × Nat × Nat) :=
  {w | w.1.Prime ∧ Odd w.1 ∧ 1<w.2.1 ∧ 1<w.2.2 ∧
    (Odd (Nat.fib w.2.1) ∨ Odd (Nat.fib w.2.2)) ∧ w.1+Nat.fib w.2.1+Nat.fib w.2.2^2=n}

private theorem odd_mod {k : Nat} (h : Odd k) : k%2=1 := by
  obtain ⟨j,hj⟩ := h
  omega

theorem prime_injective {n : Nat} (prog : n%5193801690=4217622774 ∨ n%78265218570=62072857311) :
    Set.InjOn Prod.fst (representations n) := by
  rintro ⟨p,s,t⟩ one ⟨q,b,u⟩ two shared
  change p=q at shared
  subst q
  obtain ⟨hp,ho,hs,ht,ad,h⟩ := one
  obtain ⟨_,_,hb,hu,bd,h'⟩ := two
  obtain ⟨rfl,rfl⟩ := NatFibProgressions.unique hp ho prog hs ht hb hu
    (ad.imp odd_mod odd_mod) (bd.imp odd_mod odd_mod) h h'
  rfl

theorem finite {n : Nat} (prog : n%5193801690=4217622774 ∨ n%78265218570=62072857311) :
    (representations n).Finite := by
  apply Set.Finite.of_finite_image _ (prime_injective prog)
  apply (Finset.range (n+1)).finite_toSet.subset
  rintro p ⟨⟨q,s,t⟩,h,rfl⟩
  obtain ⟨_,_,_,_,_,eq⟩ := h
  change q∈Finset.range (n+1)
  apply Finset.mem_range.mpr
  change q+Nat.fib s+Nat.fib t^2=n at eq
  omega

/-- On both progressions the OEIS count is exactly the number of distinct odd prime summands. -/
theorem count_distinct_primes {n : Nat}
    (prog : n%5193801690=4217622774 ∨ n%78265218570=62072857311) :
    (representations n).ncard=(Prod.fst '' representations n).ncard :=
  (prime_injective prog).ncard_image.symm

#print axioms prime_injective
#print axioms finite
#print axioms count_distinct_primes
end A154258.NatFibPrimeCount
