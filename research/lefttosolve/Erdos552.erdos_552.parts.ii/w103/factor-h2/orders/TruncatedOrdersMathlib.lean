import TruncatedOrders
import Mathlib.NumberTheory.Bertrand

/-! The explicit all-order bound with Mathlib's prime numbers and Bertrand's theorem. -/
namespace Ramsey552.TruncatedOrders

theorem native_prime {p : Nat} (hp : p.Prime) : Prime p := by
  refine ⟨hp.two_le,?_⟩
  intro d h
  exact (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)

theorem every_order {k n : Nat} (hk : 2≤k) (even : k%2=0) (room : (2*(k+1))^2≤n) :
    RegularOrders.ExistsAt k n := by
  apply threshold _ hk even room
  intro s pos
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul s pos
  exact ⟨p,native_prime hp,lo,hi⟩

theorem no_prime {k n c : Nat} (hk : 2≤k) (even : k%2=0) (lo : (k+c+1)^2≤n)
    (hi : n<(k+c+3)^2) (absent : ¬RegularOrders.ExistsAt k n) :
    ∀ p, k+c+3≤p → p≤k+2*c+1 → ¬p.Prime := by
  intro p left right hp
  exact prime_free hk even lo hi absent p left right (native_prime hp)

#print axioms native_prime
#print axioms every_order
#print axioms no_prime
end Ramsey552.TruncatedOrders
