import PrimeOrder
import FullLiftOrbit

namespace A226014

theorem prime_high_impossible (p e c x : ℕ) [Fact p.Prime] (ho : Odd p)
    (hs : 0 < padicValNat p (2^(orderOf (2 : ZMod p))-1))
    (hhigh : 2 * padicValNat p (2^(orderOf (2 : ZMod p))-1) ≤ e)
    (hc : 0 < c) (hx : 0 < x) (hr : (oddStep (p^e))^[c] 1 = 1)
    (hm : ∀ j, 0 < j → j < c → (oddStep (p^e))^[j] 1 ≠ 1)
    (heq : p^e-1 = 2^x*c) : False := by
  let s := padicValNat p (2^(orderOf (2 : ZMod p))-1)
  change 0 < s at hs
  change 2*s ≤ e at hhigh
  have hprime : p.Prime := Fact.out
  have hp : 3 ≤ p := by
    have h₂ := hprime.two_le
    obtain ⟨k, hk⟩ := ho
    omega
  have hpower : p^(e-s)*p^s = p^e := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hR : 2 < p^s := by
    have hb : p^1 ≤ p^s := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at hb
    omega
  have hmR : p^s ≤ p^(e-s) := Nat.pow_le_pow_right (by omega) (by omega)
  have hordR : orderOf (2 : ZMod (p^s)) = orderOf (2 : ZMod p) := by
    rw [order_two_prime_power p s ho hs]
    change _ * p^(s-s) = _
    simp
  have hord : orderOf (2 : ZMod (p^(e-s)*p^s)) =
      p^(e-s)*orderOf (2 : ZMod (p^s)) := by
    rw [hpower, order_two_prime_power p e ho (by omega), hordR]
    exact Nat.mul_comm _ _
  apply full_lift_orbit_impossible (p^s) (p^(e-s)) c x hR (ho.pow _) (ho.pow _)
    hmR (Support.prime_power_support p s (e-s) hs) hord hc hx
  · simpa only [hpower] using hr
  · simpa only [hpower] using hm
  · simpa only [hpower] using heq

end A226014
