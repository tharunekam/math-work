import SemiprimeGCD
import Mathlib.FieldTheory.Finite.Basic

namespace A226014

theorem semiprime_order_dvd_lcm (p q a : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p.Coprime q) (hp : (a : ZMod p) ≠ 0) (hq : (a : ZMod q) ≠ 0) :
    orderOf (a : ZMod (p*q)) ∣ Nat.lcm (p-1) (q-1) := by
  apply orderOf_dvd_of_pow_eq_one
  apply (ZMod.chineseRemainder hpq).injective
  rw [map_pow, map_natCast, map_one]
  apply Prod.ext
  · change (a : ZMod p) ^ Nat.lcm (p-1) (q-1) = 1
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact dvd_trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hp)) (Nat.dvd_lcm_left _ _)
  · change (a : ZMod q) ^ Nat.lcm (p-1) (q-1) = 1
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact dvd_trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq)) (Nat.dvd_lcm_right _ _)

theorem semiprime_period_bounds (p q a : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p.Coprime q) (h : orderOf (a : ZMod (p*q)) ∣ p*q-1) :
    orderOf (a : ZMod (p*q)) ∣ Nat.gcd (p-1) (q-1) := by
  have hp2 := hp.out.two_le
  have hq2 := hq.out.two_le
  have hfour : 4 ≤ p*q := Nat.mul_le_mul hp2 hq2
  have hn : p*q-1 ≠ 0 := by omega
  have power : (a : ZMod (p*q)) ^ (p*q-1) = 1 := orderOf_dvd_iff_pow_eq_one.mp h
  have nonzero (r : ℕ) [Fact r.Prime] (hr : r ∣ p*q) : (a : ZMod r) ≠ 0 := by
    have hpwr := congrArg (ZMod.castHom hr (ZMod r)) power
    have hpwr' : (a : ZMod r) ^ (p*q-1) = 1 := by simpa only [map_pow, map_natCast, map_one] using hpwr
    intro bad
    rw [bad, zero_pow hn] at hpwr'
    exact zero_ne_one hpwr'
  have hl := semiprime_order_dvd_lcm p q a hpq (nonzero p (dvd_mul_right _ _))
    (nonzero q (dvd_mul_left _ _))
  have ht := Nat.dvd_gcd h hl
  have hpred := gcd_product_predecessor (p-1) (q-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.sub_add_cancel (by omega : 1 ≤ q)] at hpred
  rwa [← hpred]

end A226014

#print axioms A226014.semiprime_period_bounds
