import PrimeFiber
import PrimeRulerOrders
import InteriorOrders

/-! Both parities of the order are covered by the same prime construction. -/
namespace Ramsey552.PrimeOrderBounds
open RegularOrders

theorem fixed_prime {k n p : Nat} (kpos : 0<k) (keven : k%2=0) (podd : p%2=1)
    (largePrime : 2<p) (prime : PrimeRuler.PrimeDivisor p) (lo : k<p) (hi : p<2*k)
    (room : 18*(k*k)+2*k≤n) : ExistsAt k n := by
  let s := PrimeRuler.ruler (k:=k) largePrime prime (Nat.le_of_lt lo)
  have anchor := PrimeFiber.possible prime lo
  have parity : ((k+1)*p)%2=1 := by simp [Nat.mul_mod,Nat.add_mod,keven,podd]
  apply QuadraticTail.all_after_odd (fun _ ev bound => QuadraticTail.even_orders kpos hi s ev bound) parity anchor
  have size : (k+1)*p ≤ 2*(k*k)+2*k := calc
    _ ≤ (k+1)*(2*k) := Nat.mul_le_mul_left (k+1) (Nat.le_of_lt hi)
    _ = _ := by simp only [Nat.add_mul,Nat.one_mul,Nat.mul_left_comm k 2]
  omega

theorem interior {k c p : Nat} (prime : PrimeRuler.PrimeDivisor p)
    (room : (c+1)*(c+1)≤2*k) (eq : p=k+2*c+3) :
    ∃ n, (k+c+1)^2≤n ∧ n<(k+c+3)^2 ∧ ExistsAt k n :=
  InteriorOrders.supported room eq (PrimeFiber.possible prime (by omega))

#print axioms fixed_prime
#print axioms interior
end Ramsey552.PrimeOrderBounds
