import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1
import Mathlib

namespace OMA.Erdos936PrimeOrder

private theorem cube_of_complementary_factor (p t : ℕ)
    (hdiv : t ∣ 2 ^ (2 * p) - 2 ^ p + 1) :
    ((2 : ZMod t) ^ p) ^ 3 = -1 := by
  have hle : 2 ^ p ≤ 2 ^ (2 * p) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcast := (ZMod.natCast_eq_zero_iff _ _).2 hdiv
  rw [Nat.cast_add, Nat.cast_sub hle] at hcast
  have hquad : ((2 : ZMod t) ^ p) ^ 2 - (2 : ZMod t) ^ p + 1 = 0 := by
    simpa [two_mul, pow_add, pow_two] using hcast
  linear_combination ((2 : ZMod t) ^ p + 1) * hquad

theorem prime_divides_predecessor (p t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : t.Prime) (ht3 : 3 < t) (hdiv : t ∣ 2 ^ (2 * p) - 2 ^ p + 1) :
    p ∣ t - 1 := by
  letI : Fact t.Prime := ⟨ht⟩
  have hcube := cube_of_complementary_factor p t hdiv
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpow : (-8 : ZMod t) ^ p = 1 := calc
    (-8 : ZMod t) ^ p = -((8 : ZMod t) ^ p) := hodd.neg_pow _
    _ = -(((2 : ZMod t) ^ p) ^ 3) := by
      rw [show (8 : ZMod t) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm 3 p]
    _ = 1 := by rw [hcube, neg_neg]
  have hne_one : (-8 : ZMod t) ≠ 1 := by
    intro h
    have hz : ((9 : ℕ) : ZMod t) = 0 := by
      change (9 : ZMod t) = 0
      linear_combination -h
    have ht9 : t ∣ 3 * 3 := (ZMod.natCast_eq_zero_iff 9 t).1 hz
    have htdiv : t ∣ 3 := (ht.dvd_mul.mp ht9).elim id id
    exact (not_le_of_gt ht3) (Nat.le_of_dvd (by decide) htdiv)
  have hne_zero : (-8 : ZMod t) ≠ 0 := by
    intro h
    simp [h, hp.ne_zero] at hpow
  have hord : orderOf (-8 : ZMod t) = p :=
    ((Nat.dvd_prime hp).1 (orderOf_dvd_iff_pow_eq_one.mpr hpow)).resolve_left
      (fun h => hne_one (orderOf_eq_one_iff.mp h))
  rw [← hord]
  exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hne_zero)

end OMA.Erdos936PrimeOrder

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1.H2 := by
  intro p t hp hp5 ht ht3 hdiv
  have hd := OMA.Erdos936PrimeOrder.prime_divides_predecessor p t hp hp5 ht ht3 hdiv
  have hle := Nat.le_of_dvd (by omega : 0 < t - 1) hd
  omega
