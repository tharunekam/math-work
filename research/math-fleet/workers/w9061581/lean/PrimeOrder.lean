import Mathlib

namespace A226014

theorem order_two_dvd_iff (n k : ℕ) :
    orderOf (2 : ZMod n) ∣ k ↔ n ∣ 2^k - 1 := by
  have hpos : 1 ≤ (2:ℕ)^k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k (by decide))
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff]
  simp [Nat.cast_sub hpos, sub_eq_zero]

theorem binary_lte_dvd (p d h j : ℕ) [hp : Fact p.Prime] (ho : Odd p)
    (hd : 0 < d) (hh : 0 < h) (hdiv : p ∣ 2^d-1) :
    p^j ∣ 2^(d*h)-1 ↔ p^(j - padicValNat p (2^d-1)) ∣ h := by
  have hx : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  have hp2 := hp.out.two_le
  have hnd : ¬ p ∣ (2:ℕ)^d := by
    intro h
    have hsmall := Nat.le_of_dvd (by decide : 0 < 2) (hp.out.dvd_of_dvd_pow h)
    rcases ho with ⟨a, ha⟩
    omega
  have val := padicValNat.pow_sub_pow (p:=p) (x:=2^d) (y:=1) ho hx hdiv hnd hh.ne'
  simp only [one_pow] at val
  have hn := one_lt_pow₀ hx hh.ne'
  rw [pow_mul, padicValNat_dvd_iff_le (by omega),
    padicValNat_dvd_iff_le hh.ne', val]
  omega

theorem binary_prime_power_exponents (p d j k : ℕ) [hp : Fact p.Prime]
    (ho : Odd p) (hd : 0 < d) (hj : 0 < j) (hk : 0 < k)
    (hbase : ∀ h, 0 < h → (p ∣ 2^h-1 ↔ d ∣ h)) :
    p^j ∣ 2^k-1 ↔ d * p^(j-padicValNat p (2^d-1)) ∣ k := by
  let s := padicValNat p (2^d-1)
  have hdiv := (hbase d hd).mpr (dvd_refl d)
  constructor
  · intro he
    obtain ⟨b, hb⟩ := (hbase k hk).mp (dvd_trans (dvd_pow_self p hj.ne') he)
    have hbpos : 0 < b := by
      by_contra nh
      have hbz : b=0 := by omega
      simp [hbz] at hb
      omega
    have hh := (binary_lte_dvd p d b j ho hd hbpos hdiv).mp (hb ▸ he)
    obtain ⟨a,ha⟩ := hh
    exact ⟨a, by rw [hb, ha, Nat.mul_assoc]⟩
  · rintro ⟨a,ha⟩
    let b := p^(j-s)*a
    have he : k = d*b := by simpa [b,s,Nat.mul_assoc] using ha
    have hb : 0 < b := by
      by_contra hh
      have hz : b=0 := by omega
      simp [hz] at he
      omega
    rw [he]
    apply (binary_lte_dvd p d b j ho hd hb hdiv).mpr
    exact ⟨a, rfl⟩

theorem order_two_prime_power (p j : ℕ) [hp : Fact p.Prime] (ho : Odd p) (hj : 0 < j) :
    orderOf (2 : ZMod (p^j)) =
      orderOf (2 : ZMod p) * p^(j - padicValNat p (2^(orderOf (2 : ZMod p))-1)) := by
  let d := orderOf (2 : ZMod p)
  have hp2 := hp.out.two_le
  have nz : (2 : ZMod p) ≠ 0 := by
    intro he
    have hs := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp he)
    rcases ho with ⟨a,ha⟩
    omega
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one
    (ZMod.pow_card_sub_one_eq_one nz)) (by omega)
  let M := d*p^(j-padicValNat p (2^d-1))
  have hm : 0 < M := Nat.mul_pos hd (pow_pos hp.out.pos _)
  have bridge (k : ℕ) (hk : 0 < k) : orderOf (2 : ZMod (p^j)) ∣ k ↔ M ∣ k :=
    (order_two_dvd_iff _ _).trans (binary_prime_power_exponents p d j k ho hd hj hk
      (fun h _ => (order_two_dvd_iff p h).symm))
  have left := (bridge M hm).mpr (dvd_refl M)
  exact Nat.dvd_antisymm left ((bridge _ (Nat.pos_of_dvd_of_pos left hm)).mp (dvd_refl _))

end A226014

#print axioms A226014.order_two_prime_power
