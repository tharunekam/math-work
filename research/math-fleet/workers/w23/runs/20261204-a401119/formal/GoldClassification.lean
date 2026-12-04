import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Gold
import FleetResearch.W23.A401119.EvenFloor
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem gold_large_common_divisor_obstruction {n k t : ℕ} (hn : n ≠ 0) (ht : 3 ≤ t)
    (htn : t ∣ n) (htk : t ∣ k) : 2^t ≤ diffUnif n (2^k+1) := by
  have hq : 8 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  obtain ⟨j, rfl⟩ := htk
  have h : Nat.ModEq (2^t-1) (2^(t*j)) 1 := by
    rw [pow_mul]
    simpa only [one_pow] using (power_period t).pow j
  have hp := h.add_right 1
  change (2^(t*j)+1)%(2^t-1) = 2%(2^t-1) at hp
  rw [Nat.mod_eq_of_lt (by omega : 2 < 2^t-1)] at hp
  exact frobenius_subfield_obstruction (j:=1) (by omega) hn htn (Nat.succ_ne_zero _) hp

theorem gold_unit_index_even {n k : ℕ} (he : Even n)
    (hc : Nat.gcd (2^k+1) (2^n-1) = 1) : Even k := by
  rcases Nat.even_or_odd k with h | h
  · exact h
  · have hplus : 3 ∣ 2^k+1 := by
      simpa only [one_pow] using h.nat_add_dvd_pow_add_pow 2 1
    have hthree := Nat.dvd_gcd hplus (three_dvd_mersenne_of_even he)
    rw [hc] at hthree
    norm_num at hthree

theorem gold_unit_du_four_gcd {n k : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hc : Nat.gcd (2^k+1) (2^n-1) = 1) (hd : diffUnif n (2^k+1) = 4) :
    Nat.gcd n k = 2 := by
  have ht : 2 ∣ Nat.gcd n k := Nat.dvd_gcd (even_iff_two_dvd.mp he)
    (even_iff_two_dvd.mp (gold_unit_index_even he hc))
  have hpos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k (by omega)
  by_contra hne
  have hg : 3 ≤ Nat.gcd n k := by omega
  have h := gold_large_common_divisor_obstruction (by omega : n ≠ 0) hg
    (Nat.gcd_dvd_left n k) (Nat.gcd_dvd_right n k)
  have hb : 8 ≤ 2^(Nat.gcd n k) := Nat.pow_le_pow_right (by decide : 0 < 2) hg
  omega

theorem gold_gcd_two_unit_odd_half {n k : ℕ} (he : Even n)
    (hc : Nat.gcd (2^k+1) (2^n-1) = 1) (hg : Nat.gcd n k = 2) : Odd (n/2) := by
  by_contra hno
  have hpar : n % 2 = 0 := Nat.even_iff.mp he
  have h4n : 4 ∣ n := by rw [Nat.odd_iff] at hno; omega
  have heK := Nat.even_iff.mp (gold_unit_index_even he hc)
  have h4k : ¬ 4 ∣ k := by
    intro hk
    have hh := Nat.dvd_gcd h4n hk
    rw [hg] at hh
    norm_num at hh
  have hodd : Odd (k/2) := Nat.odd_iff.mpr (by omega)
  have hplus : 5 ∣ 2^k+1 := by
    have hh := hodd.nat_add_dvd_pow_add_pow 4 1
    have hp : (4 : ℕ)^(k/2) = 2^k := by
      rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, show 2*(k/2) = k by omega]
    simpa only [one_pow, hp] using hh
  have h15 : 15 ∣ 2^n-1 := by
    have hh := Nat.pow_sub_one_mod_pow_sub_one 2 4 n
    have hmod := Nat.mod_eq_zero_of_dvd h4n
    norm_num [hmod] at hh
    exact Nat.dvd_of_mod_eq_zero hh
  have h5 : 5 ∣ 2^n-1 := dvd_trans (by decide : 5 ∣ 15) h15
  have hh := Nat.dvd_gcd hplus h5
  rw [hc] at hh
  norm_num at hh

theorem gold_unit_du_four_iff {n k : ℕ} (hn : 2 ≤ n) (he : Even n) :
    Nat.gcd (2^k+1) (2^n-1) = 1 ∧ diffUnif n (2^k+1) = 4 ↔
      Nat.gcd n k = 2 ∧ Odd (n/2) := by
  constructor
  · rintro ⟨hc, hd⟩
    have hg := gold_unit_du_four_gcd hn he hc hd
    exact ⟨hg, gold_gcd_two_unit_odd_half he hc hg⟩
  · rintro ⟨hg, ho⟩
    exact ⟨gold_exponent_gcd hg ho, diffUnif_gold_of_gcd_two hn hg⟩

end MathFleet.W23.A401119
