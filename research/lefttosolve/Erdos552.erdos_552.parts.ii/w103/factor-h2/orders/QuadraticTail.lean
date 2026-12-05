import RegularOrders

/-! An explicit all-orders threshold from a prime ruler and a small odd-order graph. -/
namespace Ramsey552.QuadraticTail
open Ramsey552.RegularOrders

/-- No wrap-around is possible between two ruler sums at these even orders. -/
theorem even_orders {k p n : Nat} (hk : 0<k) (hp : p<2*k)
    (s : CyclicRuler.Ruler k (2*p*k)) (even : n%2=0) (large : 16*(k*k)≤n) :
    ExistsAt k n := by
  have gap := Nat.mul_lt_mul_of_pos_right hp hk
  have double : 2*(2*p*k)<n/2 := by
    simp only [Nat.mul_assoc] at gap ⊢
    omega
  have h := ruler_order (m:=n/2) s double
  have eq : n/2+n/2=n := by omega
  exact eq ▸ h

/-- Add a small odd component exactly when the target order is odd. -/
theorem all_after_odd {k a n : Nat} (evenTail : ∀ m, m%2=0 → 16*(k*k)≤m → ExistsAt k m)
    (odd : a%2=1) (anchor : ExistsAt k a) (large : 16*(k*k)+a≤n) : ExistsAt k n := by
  by_cases even : n%2=0
  · exact evenTail n even (by omega)
  · have ha : n-a+a=n := by omega
    exact ha ▸ add (evenTail (n-a) (by omega) (by omega)) anchor

/-- If q is the smallest power of two at least k, the odd anchor has the necessary size. -/
theorem anchor_bound {k q : Nat} (hq : q≤2*k) : (k+1)*(q-1)≤2*(k*k)+2*k := by
  have b := Nat.mul_le_mul_left (k+1) (Nat.le_trans (Nat.sub_le q 1) hq)
  simpa only [Nat.add_mul,Nat.one_mul,Nat.mul_left_comm k 2] using b

theorem all_orders {k p q : Nat} (hk : 0<k) (hp : p<2*k) (hq : q≤2*k)
    (s : CyclicRuler.Ruler k (2*p*k)) (odd : ((k+1)*(q-1))%2=1)
    (anchor : ExistsAt k ((k+1)*(q-1))) (n : Nat) (large : 18*(k*k)+2*k≤n) :
    ExistsAt k n := by
  apply all_after_odd (fun _ ev big => even_orders hk hp s ev big) odd anchor
  have h := anchor_bound hq
  omega

#print axioms even_orders
#print axioms all_after_odd
#print axioms anchor_bound
#print axioms all_orders
end Ramsey552.QuadraticTail
