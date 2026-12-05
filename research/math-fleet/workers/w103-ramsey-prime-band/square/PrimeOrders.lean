import PrimeOrderBounds
import PrimeRulerMathlib
import InteriorOrders
import Mathlib.Data.Nat.Prime.Infinite

/-! A uniform quadratic order bound and supported orders inside the original square band. -/
namespace Ramsey552.PrimeOrders
open RegularOrders

/-- Every positive even degree occurs at every order above an explicit quadratic bound. -/
theorem every_order {k n : Nat} (positive : 0<k) (even : k%2=0)
    (large : 18*(k*k)+2*k≤n) : ExistsAt k n := by
  obtain ⟨p,prime,big,lower,upper,_⟩ := PrimeRuler.exists_ruler (k:=k) (by omega)
  have odd : p%2=1 := prime.eq_two_or_odd.resolve_left (by omega)
  have strict : k<p := by omega
  exact PrimeOrderBounds.fixed_prime positive even odd big (PrimeRuler.primeDivisor_of_prime prime) strict upper large

/-- For each band offset, arbitrarily large even degrees support an order inside that band. -/
theorem arbitrarily_large_in_band (c K : Nat) :
    ∃ k, K≤k ∧ k%2=0 ∧ ∃ n, (k+c+1)^2≤n ∧ n<(k+c+3)^2 ∧ ExistsAt k n := by
  obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes (K+(c+1)*(c+1)+2*c+5)
  have odd : p%2=1 := prime.eq_two_or_odd.resolve_left (by omega)
  let k := p-(2*c+3)
  have eq : p=k+2*c+3 := by dsimp [k];omega
  exact ⟨k,by omega,by omega,PrimeOrderBounds.interior (PrimeRuler.primeDivisor_of_prime prime) (by omega) eq⟩

#print axioms every_order
#print axioms arbitrarily_large_in_band
end Ramsey552.PrimeOrders
