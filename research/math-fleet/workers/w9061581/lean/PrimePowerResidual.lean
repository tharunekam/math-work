import PrimeOrder
import GroupBounds
import PrimeRatioLower
import PrimeRatioBounds

namespace A226014

theorem prime_two_order_data (p : ℕ) [hp : Fact p.Prime] (ho : Odd p) :
    0 < orderOf (2 : ZMod p) ∧ orderOf (2 : ZMod p) ≤ p-1 ∧
    0 < padicValNat p (2^(orderOf (2 : ZMod p))-1) := by
  let d := orderOf (2 : ZMod p)
  have hp2 := hp.out.two_le
  have nz : (2 : ZMod p) ≠ 0 := by
    intro he
    have h := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp he)
    obtain ⟨a,ha⟩ := ho
    omega
  have hD : d ∣ p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hD (by omega)
  have hbig := one_lt_pow₀ (show 1 < (2:ℕ) by decide) hd.ne'
  have div : p^1 ∣ 2^d-1 := by simpa using (order_two_dvd_iff p d).mp (dvd_refl d)
  have hval := (padicValNat_dvd_iff_le (by omega : 2^d-1 ≠ 0)).mp div
  exact ⟨hd, Nat.le_of_dvd (by omega) hD, hval⟩

theorem seven_le_of_two_valuation (p : ℕ) [hp : Fact p.Prime] (ho : Odd p)
    (hs : 2 ≤ padicValNat p (2^(orderOf (2 : ZMod p))-1)) : 7 ≤ p := by
  let d := orderOf (2 : ZMod p)
  have hd : 0 < d := (prime_two_order_data p ho).1
  have hbig : 1 < (2:ℕ)^d := one_lt_pow₀ (show 1 < (2:ℕ) by decide) hd.ne'
  have hsq : p^2 ∣ 2^d-1 := (padicValNat_dvd_iff_le (by omega : 2^d-1 ≠ 0)).mpr hs
  have hp2 := hp.out.two_le
  have nz : (2 : ZMod p) ≠ 0 := by
    intro he
    have h := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp he)
    obtain ⟨a,ha⟩ := ho
    omega
  have hD : d ∣ p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have test := (order_two_dvd_iff (p^2) (p-1)).mp
    (dvd_trans ((order_two_dvd_iff (p^2) d).mpr hsq) hD)
  by_contra small
  obtain ⟨a,ha⟩ := ho
  have cases : p=3 ∨ p=5 := by omega
  rcases cases with rfl|rfl <;> norm_num at test

theorem least_cycle_lt_order (n c : ℕ) (hn : 2 < n) (ho : Odd n) (hc : 0 < c)
    (hr : (oddStep n)^[c] 1 = 1)
    (hm : ∀ k, 0 < k → k < c → (oddStep n)^[k] 1 ≠ 1) :
    c < orderOf (2 : ZMod n) := by
  letI : NeZero n := ⟨by omega⟩
  let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr ho)
  have hu : (u : ZMod n) = 2 := ZMod.coe_unitOfCoprime _ _
  obtain ⟨a,ha⟩ := ho
  have hcount := odd_powers_card n c (by omega) (by omega) u hu hc hr hm
  have hbound := odd_count_lt_order n hn u hu
  rw [hcount] at hbound
  rwa [← hu, orderOf_units]

/-- For an odd prime power below twice the lifting threshold, any candidate
cycle must be a square with c smaller than p−1 and a base-two Wieferich prime. -/
theorem residual_square_of_cycle (p e x c : ℕ) [hp : Fact p.Prime]
    (ho : Odd p) (he : 2 ≤ e)
    (hsmall : e < 2*padicValNat p (2^(orderOf (2 : ZMod p))-1))
    (hcount : c < orderOf (2 : ZMod (p^e))) (hcycle : p^e-1 = 2^x*c) :
    e=2 ∧ c < p-1 ∧ 2 ≤ padicValNat p (2^(orderOf (2 : ZMod p))-1) := by
  let d := orderOf (2 : ZMod p)
  let s := padicValNat p (2^d-1)
  let t := min e s
  change e < 2*s at hsmall
  have hp2 := hp.out.two_le
  have hs2 : 2 ≤ s := by omega
  have ht2 : 2 ≤ t := by dsimp [t]; omega
  have hte : t ≤ e := min_le_left _ _
  have hbal : e ≤ 2*t-1 := by dsimp [t]; omega
  have hdata := prime_two_order_data p ho
  have hdle : d ≤ p-1 := hdata.2.1
  rw [order_two_prime_power p e ho (by omega)] at hcount
  change c < d * p^(e-s) at hcount
  have hdiff : e-t = e-s := by dsimp [t]; omega
  have cap : c < (p-1)*p^(e-t) := by
    rw [hdiff]
    exact lt_of_lt_of_le hcount (Nat.mul_le_mul_right _ hdle)
  have hgt := ratio_lower_from_order_bound p e t c (2^x) (by omega) (by omega)
    hte cap (by have hpos := pow_pos hp.out.pos e; omega)
  have hdvd : 2^x ∣ p^e-1 := ⟨c,hcycle⟩
  by_cases h2 : e=2
  · have hzero : e-s = 0 := by omega
    rw [hzero,pow_zero,Nat.mul_one] at hcount
    exact ⟨h2, lt_of_lt_of_le hcount hdle, hs2⟩
  exfalso
  rcases Nat.even_or_odd e with hven|hod
  · obtain ⟨a,ha⟩ := hven
    have ht3 : 3 ≤ t := by dsimp [t]; omega
    have hseven := seven_le_of_two_valuation p ho hs2
    have hu := two_power_even_exponent_bound p e x (by omega) ho ⟨a,ha⟩ (by omega) hdvd
    have hdom := power_dominates_even_exponent p (t-3) hseven
    rw [show 2*(t-3)+5=2*t-1 by omega, show t-3+2=t-1 by omega] at hdom
    have hf := Nat.mul_le_mul_right (p+1) hbal
    rw [Nat.mul_comm e (p+1)] at hf
    omega
  · have div := two_power_odd_exponent p e x ho hod hdvd
    have hu := Nat.le_of_dvd (by omega : 0<p-1) div
    have hp_le : p ≤ p^(t-1) := by
      simpa using (Nat.pow_le_pow_right hp.out.pos (by omega : 1 ≤ t-1))
    omega

end A226014

#print axioms A226014.residual_square_of_cycle
