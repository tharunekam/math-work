import PrimeRuler
import QuadraticTail

namespace Ramsey552.PrimeRuler

/-- Bertrand's standard upper bound at k−1 gives the strict width p<2k. -/
theorem ruler_of_bertrand {prime : Nat→Prop}
    (euclid : ∀ {p}, prime p → PrimeDivisor p) (three : prime 3)
    (bertrand : ∀ n : Nat, n ≠ 0 → ∃ p, prime p ∧ n<p ∧ p≤2*n)
    {k : Nat} (hk : 2≤k) :
    ∃ p, prime p ∧ 2<p ∧ k≤p ∧ p<2*k ∧ Nonempty (CyclicRuler.Ruler k (2*p*k)) := by
  by_cases small : k≤3
  · exact ⟨3,three,by omega,small,by omega,⟨ruler (by decide) (euclid three) small⟩⟩
  · obtain ⟨p,hp,lower,upper⟩ := bertrand (k-1) (by omega)
    have large : 2<p := by omega
    have size : k≤p := by omega
    exact ⟨p,hp,large,size,by omega,⟨ruler large (euclid hp) size⟩⟩

/-- The prime-divisor property and the usual Bertrand statement yield the even-order tail. -/
theorem quadratic_even_orders {prime : Nat→Prop}
    (euclid : ∀ {p}, prime p → PrimeDivisor p) (three : prime 3)
    (bertrand : ∀ n : Nat, n ≠ 0 → ∃ p, prime p ∧ n<p ∧ p≤2*n)
    {k n : Nat} (hk : 2≤k) (even : n%2=0) (large : 16*(k*k)≤n) :
    RegularOrders.ExistsAt k n := by
  obtain ⟨_,_,_,_,width,⟨s⟩⟩ := ruler_of_bertrand euclid three bertrand hk
  exact QuadraticTail.even_orders (by omega) width s even large

#print axioms ruler_of_bertrand
#print axioms quadratic_even_orders
end Ramsey552.PrimeRuler
