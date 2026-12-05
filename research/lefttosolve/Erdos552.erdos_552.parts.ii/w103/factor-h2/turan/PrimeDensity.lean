import TruncatedOrders
import RelativePrimes

/-! Regular quadrilateral-free graphs of asymptotically optimal degree at every order. -/
namespace Ramsey552.PrimeDensity

theorem primes : ∀ q : Nat, 0<q → ∃ B, ∀ s, B≤s →
    ∃ p, TruncatedOrders.Prime p ∧ s<p ∧ q*p≤(q+1)*s := by
  intro q qpos
  obtain ⟨A,hA⟩ := RelativePrimes.intervals q qpos
  refine ⟨A,?_⟩
  intro s large
  obtain ⟨p,prime,lower,upper⟩ := hA s large
  have ordinary : TruncatedOrders.Prime p := by
    refine ⟨prime.two_le,?_⟩
    intro a mod
    exact (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero mod)
  exact ⟨p,ordinary,lower,upper⟩

/-- A loss of at most an arbitrary relative fraction, plus the integer rounding term. -/
theorem every_large_order (d : Nat) (positive : 0<d) :
    ∃ B : Nat, ∀ n : Nat, B≤n.sqrt →
      ∃ k : Nat, k%2=0 ∧ RegularOrders.ExistsAt k n ∧ d*n.sqrt≤(d+1)*(k+3) :=
  TruncatedOrders.asymptotic_degree primes d positive

#print axioms primes
#print axioms every_large_order
end Ramsey552.PrimeDensity
