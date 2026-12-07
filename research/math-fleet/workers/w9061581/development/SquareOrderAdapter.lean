import PrimeOrder
import SquareLift

namespace W9061581

theorem square_ratio_impossible (p c x : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (ho : Odd p) (hs : 2 ≤ padicValNat p (2^(orderOf (2 : ZMod p))-1))
    (hc : c < p-1) (h : p^2-1 = 2^x*c) : False := by
  have horder : orderOf (2 : ZMod (p^2)) = orderOf (2 : ZMod p) := by
    rw [A226014.order_two_prime_power p 2 ho (by decide), Nat.sub_eq_zero_of_le hs, pow_zero, mul_one]
  have hodd : p % 2 = 1 := by obtain ⟨k,hk⟩ := ho; omega
  apply square_ratio_lift_impossible p c x hp hodd hc h
  intro k hk
  apply (A226014.order_two_dvd_iff (p^2) k).mp
  rw [horder]
  exact (A226014.order_two_dvd_iff p k).mpr hk

end W9061581
