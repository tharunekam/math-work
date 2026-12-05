import PrimeRulerOrders
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Bertrand

/-! Mathlib's native prime supplies Euclid's lemma, and Bertrand supplies the ruler width. -/
namespace Ramsey552.PrimeRuler

theorem primeDivisor_of_prime {p : Nat} (hp : Nat.Prime p) : PrimeDivisor p :=
  (Nat.prime_iff_prime_int.mp hp).2.2

def ofPrime {k p : Nat} (hp : Nat.Prime p) (oddPrime : 2<p) (size : k≤p) :
    CyclicRuler.Ruler k (2*p*k) := ruler oddPrime (primeDivisor_of_prime hp) size

theorem exists_ruler {k : Nat} (hk : 2≤k) :
    ∃ p, Nat.Prime p ∧ 2<p ∧ k≤p ∧ p<2*k ∧ Nonempty (CyclicRuler.Ruler k (2*p*k)) :=
  ruler_of_bertrand primeDivisor_of_prime (by decide : Nat.Prime 3) Nat.exists_prime_lt_and_le_two_mul hk

/-- At every even order above the quadratic threshold there is a k-regular C4-free graph. -/
theorem all_even_orders {k n : Nat} (hk : 2≤k) (even : n%2=0) (large : 16*(k*k)≤n) :
    RegularOrders.ExistsAt k n :=
  quadratic_even_orders primeDivisor_of_prime (by decide : Nat.Prime 3)
    Nat.exists_prime_lt_and_le_two_mul hk even large

#print axioms primeDivisor_of_prime
#print axioms ofPrime
#print axioms exists_ruler
#print axioms all_even_orders
end Ramsey552.PrimeRuler
