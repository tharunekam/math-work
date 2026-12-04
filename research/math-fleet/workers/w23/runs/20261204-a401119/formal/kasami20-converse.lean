import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.KasamiConverse
import FleetResearch.W23.A401119.Phi25Kasami
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem kasami_twenty_residue {n k : ℕ} (hn : 20 ∣ n) (hg : Nat.gcd n k = 2) :
    kasamiExponent k % 1048575 = 13 ∨ kasamiExponent k % 1048575 = 4033 ∨
      kasamiExponent k % 1048575 = 1032448 ∨ kasamiExponent k % 1048575 = 851968 := by
  have htwo : 2 ∣ k := hg ▸ Nat.gcd_dvd_right n k
  have hfour : ¬ 4 ∣ k := by
    intro h
    have hh := Nat.dvd_gcd ((by decide : 4 ∣ 20).trans hn) h
    rw [hg] at hh
    norm_num at hh
  have hfive : ¬ 5 ∣ k := by
    intro h
    have hh := Nat.dvd_gcd ((by decide : 5 ∣ 20).trans hn) h
    rw [hg] at hh
    norm_num at hh
  have hk : k % 20 = 2 ∨ k % 20 = 6 ∨ k % 20 = 14 ∨ k % 20 = 18 := by omega
  have hp := kasami_power_reduce_period (m := 1048575) (p := 20) (by decide) k
  rcases hk with h | h | h | h
  · rw [h] at hp
    exact Or.inl (kasami_modEq_of_power (r := 13) hp (by decide))
  · rw [h] at hp
    exact Or.inr (Or.inl (kasami_modEq_of_power (r := 4033) hp (by decide)))
  · rw [h] at hp
    exact Or.inr (Or.inr (Or.inl (kasami_modEq_of_power (r := 1032448) hp (by decide))))
  · rw [h] at hp
    exact Or.inr (Or.inr (Or.inr (kasami_modEq_of_power (r := 851968) hp (by decide))))

theorem kasami_nonadmissible_of_twenty_dvd {n k : ℕ} (hn : n ≠ 0) (hd : 20 ∣ n)
    (hu : Nat.gcd (kasamiExponent k) (2 ^ n - 1) = 1) :
    diffUnif n (kasamiExponent k) ≠ 4 := by
  intro hdu
  have hne := even_iff_two_dvd.mpr ((by decide : 2 ∣ 20).trans hd)
  have hg := kasami_gcd_two_of_admissible hn hne hu hdu
  have hr := kasami_twenty_residue hd hg
  have hpos : kasamiExponent k % (2 ^ 20 - 1) ≠ 0 := by
    change kasamiExponent k % 1048575 ≠ 0
    omega
  have hs := diffUnif_subfield_mod_le (t := 20) (by decide) hn hd
    (kasamiExponent k) (Nat.ne_of_gt (kasami_exponent_positive k)) hpos
  change diffUnif 20 (kasamiExponent k % 1048575) ≤ diffUnif n (kasamiExponent k) at hs
  rw [hdu] at hs
  rcases hr with h | h | h | h
  · rw [h] at hs
    exact (Nat.not_lt_of_ge hs) four_lt_diffUnif_twenty_13
  · rw [h] at hs
    exact (Nat.not_lt_of_ge hs) four_lt_diffUnif_twenty_4033
  · rw [h] at hs
    change diffUnif 20 (2 ^ 8 * 4033) ≤ 4 at hs
    rw [diffUnif_frobenius] at hs
    exact (Nat.not_lt_of_ge hs) four_lt_diffUnif_twenty_4033
  · rw [h] at hs
    change diffUnif 20 (2 ^ 16 * 13) ≤ 4 at hs
    rw [diffUnif_frobenius] at hs
    exact (Nat.not_lt_of_ge hs) four_lt_diffUnif_twenty_13

end MathFleet.W23.A401119
