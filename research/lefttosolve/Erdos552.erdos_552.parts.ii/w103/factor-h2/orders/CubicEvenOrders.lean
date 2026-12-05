import RulerArithmetic
import RegularOrders

/-! An unconditional order bound using the elementary integer ruler. -/
namespace Ramsey552.CubicEvenOrders
open RegularOrders

theorem possible {k n : Nat} (even : n%2=0)
    (room : 4*(2*(k*k)*k+k*k)+2≤n) : ExistsAt k n := by
  have size : 2*(2*(k*k)*k+k*k)<n/2 := by omega
  have graph := ruler_order (m:=n/2) (RulerArithmetic.ruler k) size
  have order : n/2+n/2=n := by omega
  exact order ▸ graph

#print axioms possible
end Ramsey552.CubicEvenOrders
