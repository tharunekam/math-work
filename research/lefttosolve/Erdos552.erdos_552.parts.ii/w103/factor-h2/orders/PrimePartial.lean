import PrimePartialInterval
import PrimeInverseLabels

/-! Exact regularity survives every partial class throughout the prime-square interval. -/
namespace Ramsey552.PrimePartial

/-- For an odd prime p and positive even k, every order from (k+1)p through p² occurs. -/
theorem possible {k n p : Nat} (two : 2≤k) (even : k%2=0) (odd : p%2=1)
    (prime : PrimeRuler.PrimeDivisor p) (lower : (k+1)*p≤n) (upper : n≤p*p) :
    RegularOrders.ExistsAt k n := by
  apply PrimePartialInterval.interval two even odd prime _ lower upper
  intro t room cap
  exact PrimeInverseLabels.labeling odd (by omega) prime even room cap

#print axioms possible
end Ramsey552.PrimePartial
